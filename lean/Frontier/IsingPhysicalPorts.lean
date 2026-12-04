import Frontier.IsingPortContractChecks
import Frontier.IsingPortOutside

namespace Frontier.Ising.Port
open Complex
noncomputable section
private theorem goodBefore : ∀ f ∈ before, divisor f ≠ 0 := by
  simp [before,divisor]
private theorem goodAfter : ∀ f ∈ after, divisor f ≠ 0 := by
  simp [after,divisor]

private theorem commonScale :
    listScale before * listScale after * (gain:ℂ) = κ^44*512*(-72/11:ℂ)^6 := by
  norm_num [listScale,before,after,scale,κ,gain]

private theorem walshEq (k : Spin) : wave (walsh k) = character k := by
  funext s
  simp only [wave,walsh,atTab,character,charSign,embed]
  split <;> simp

private theorem timesEq (i : ℤ) (v : Eight) :
    wave (times i v) = fun s => (i:ℂ)*wave v s := by
  funext s; simp [wave,times]

private theorem flipped (v : Eight) :
    wave (midFlip v) = fun s => wave v (flip .mid s) := by
  funext s; simp [midFlip,wave]

private theorem rawAppend (bs cs : List Bond) (v : Wave) :
    raw (bs++cs) v = raw cs (raw bs v) := List.foldl_append

def normalized (r : Row) (t : ℂ) := Bond.hor r t :: cancelCols
-- The parity core is the contiguous sequence emitted by ports_parity.
def core (t : ℂ) := before.flatMap expand ++ normalized .mid (-t) ++ after.flatMap expand

private theorem blockOnMode (pre : List Fixed) (good : ∀ f ∈ pre, divisor f ≠ 0)
    (input output : Spin) (j : ℤ) (t : ℂ)
    (keep : intRun after (intRun pre (walsh input)) = times gain (walsh output))
    (flp : intRun after (midFlip (intRun pre (walsh input))) = times j (walsh output)) :
    raw (pre.flatMap expand ++ normalized .mid (-t) ++ after.flatMap expand) (character input) =
    fun s => κ*listScale pre*listScale after*((gain:ℂ)-t*(j:ℂ))*character output s := by
  let v := intRun pre (walsh input)
  have first := runSound pre good (walsh input) 1
  simp only [one_mul,walshEq] at first
  have aa := runSound after goodAfter v 1
  have bb := runSound after goodAfter (midFlip v) 1
  simp only [one_mul,v,keep,timesEq,walshEq] at aa
  simp only [one_mul,v,flp,timesEq,walshEq,flipped] at bb
  rw [rawAppend,rawAppend,first,normalized,cancelExact]
  have middle : (fun s => κ * bare (.hor .mid (-t)) (fun x => listScale pre * wave v x) s) =
    fun s => (κ*listScale pre)*wave v s + (-t*κ*listScale pre)*wave v (flip .mid s) := by
    funext s; dsimp [bare]; ring
  rw [middle,rawLinear,aa,bb]
  funext s; ring

theorem parityOnCharacter (k : Spin) (t : ℂ) :
    raw (core t) (character k) = fun s =>
      (κ^45*512*(-72/11:ℂ)^6)*(1-t*charSign (parity k))*character k s := by
  rw [core,blockOnMode before goodBefore k k _ t (checkedBranches k).1 (checkedBranches k).2]
  funext s
  cases h : parity k <;> simp only [charSign,Bool.false_eq_true,↓reduceIte,Int.cast_neg]
  · linear_combination κ*(1-t)*character k s*commonScale
  · linear_combination κ*(1+t)*character k s*commonScale

def ratio (η : ℂ) := (1-η)/(1+η)
def portColumns (η : ℂ) := normalized .mid (ratio η) ++ normalized .bot (ratio η) ++ core (ratio η)
def paperScale (η : ℂ) := κ^47 * 4096*(-72/11:ℂ)^6 * η/(1+η)^3

private theorem onBit (r : Row) (k s : Spin) :
    character k (flip r s) = charSign (match r with
      | .top => k.1 | .mid => k.2.1 | .bot => k.2.2) * character k s := by
  obtain ⟨a,b,c⟩ := k; obtain ⟨x,y,z⟩ := s
  cases r <;> cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;>
    norm_num [flip,character,charSign,parity]

private theorem phaseEdge (r : Row) (t : ℂ) (k : Spin) :
    raw (normalized r t) (character k) = fun s =>
    (κ*(1+t*charSign (match r with | .top => k.1 | .mid => k.2.1 | .bot => k.2.2)))*character k s := by
  rw [normalized,cancelExact]
  funext s; simp only [bare,onBit]; ring

theorem physicalCharacter (η : ℂ) (hm : 1+η ≠ 0) (a b : Bool) :
    raw (portColumns η) (character (false,a,b)) =
      fun s => paperScale η*(if a && b then η^2 else 1)*character (false,a,b) s := by
  rw [portColumns,rawAppend,rawAppend,phaseEdge,rawScale,phaseEdge]
  -- Pull the two leading-rail constants outside the following parity core.
  simp only [rawScale,parityOnCharacter]
  funext s
  cases a <;> cases b <;> simp [paperScale,ratio,parity,charSign] <;> field_simp <;> ring

-- Arbitrary dependence of the incoming amplitudes on ALL untouched wires.
-- The spectator starts in occupation zero, as supplied by the free boundary.
def encoded {m : ℕ} (v : (Fin m → Bool) → Bool → Bool → ℂ) (y : Fin m → Bool) : Wave :=
  fun s => ∑ a : Bool, ∑ b : Bool, v y a b * character (false,a,b) s

theorem physicalInteraction {m : ℕ} (η : ℂ) (hm : 1+η ≠ 0)
    (v : (Fin m → Bool) → Bool → Bool → ℂ) (y : Fin m → Bool) :
    physicalRun (portColumns η) (encoded v) y =
      encoded (fun x a b => paperScale η*(if a && b then η^2 else 1)*v x a b) y := by
  rw [physicalRestriction]
  unfold encoded
  simp only [rawSum,rawScale,physicalCharacter η hm]
  funext s
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

-- This is the 378-column contiguous call in permanent_general. The two
-- single-wire phases in the 394-column port normal form are emitted on
-- their home rails before the outward swaps in the full rectangle.
def parityWeight (η : ℂ) (a b : Bool) :=
  (κ^45*512*(-72/11:ℂ)^6)*(1-ratio η * charSign (xor a b))

theorem physicalParityCore {m : ℕ} (η : ℂ)
    (v : (Fin m → Bool) → Bool → Bool → ℂ) (y : Fin m → Bool) :
    physicalRun (core (ratio η)) (encoded v) y =
      encoded (fun x a b => parityWeight η a b*v x a b) y := by
  rw [physicalRestriction]
  unfold encoded
  simp only [rawSum,rawScale,parityOnCharacter,parity,Bool.false_xor,parityWeight]
  funext s
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

-- Fourier coefficient of the three active physical spins. This makes a
-- transition into spectator one, or any other data channel, observable.
def readChannel (k : Spin) (u : Wave) : ℂ :=
  (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, character k (a,b,c)*u (a,b,c))/8

private theorem readEncoded {m : ℕ} (v : (Fin m → Bool) → Bool → Bool → ℂ)
    (y : Fin m → Bool) (z a b : Bool) :
    readChannel (z,a,b) (encoded v y) = if z then 0 else v y a b := by
  cases z <;> cases a <;> cases b <;>
    simp [readChannel,encoded,character,parity,charSign] <;> ring

theorem physicalOutput {m : ℕ} (η : ℂ) (hm : 1+η ≠ 0)
    (v : (Fin m → Bool) → Bool → Bool → ℂ) (y : Fin m → Bool) (z a b : Bool) :
    readChannel (z,a,b) (physicalRun (portColumns η) (encoded v) y) =
    if z then 0 else paperScale η*(if a && b then η^2 else 1)*v y a b := by
  rw [physicalInteraction η hm,readEncoded]

-- Negative control: negate the disagreement weight of the first upper
-- vertical bond (i to -i), leaving all the other physical columns intact.
private def wrongSign : List Fixed → List Fixed
  | [] => []
  | .v .upper a b d :: fs => .v .upper (-a) (-b) d :: fs
  | f::fs => f :: wrongSign fs

private abbrev vacuum : Spin := (false,false,false)
private abbrev leak : Spin := (true,false,false)
set_option maxRecDepth 30000 in
private theorem wrongKeep : intRun after (intRun (wrongSign before) (walsh vacuum)) =
    times gain (walsh leak) := by decide_cbv
set_option maxRecDepth 30000 in
private theorem wrongFlip : intRun after (midFlip (intRun (wrongSign before) (walsh vacuum))) =
    times (-gain) (walsh leak) := by decide_cbv

def wrongColumns (η : ℂ) :=
  normalized .mid (ratio η) ++ normalized .bot (ratio η) ++
    ((wrongSign before).flatMap expand ++ normalized .mid (-(ratio η)) ++ after.flatMap expand)

theorem wrongSignLeaks (η : ℂ) (hm : 1+η ≠ 0) :
    readChannel leak (raw (wrongColumns η) (character vacuum)) =
        κ^47*4096*(-72/11:ℂ)^6/(1+η)^3 ∧
    κ^47*4096*(-72/11:ℂ)^6/(1+η)^3 ≠ 0 := by
  constructor
  · have good : ∀ f ∈ wrongSign before, divisor f ≠ 0 := by simp [before,wrongSign,divisor]
    have act := blockOnMode _ good vacuum leak _ (ratio η) wrongKeep wrongFlip
    have keepScale : listScale (wrongSign before) = listScale before := rfl
    rw [keepScale] at act
    rw [wrongColumns,rawAppend,rawAppend (normalized .mid (ratio η)) (normalized .bot (ratio η)),phaseEdge,rawScale,phaseEdge]
    simp only [rawScale,act]
    have factor : κ^47*4096*(-72/11:ℂ)^6 =
        κ^3*8*(listScale before*listScale after*(gain:ℂ)) := by
      rw [commonScale]; ring
    rw [factor]
    simp [readChannel,character,charSign,parity,ratio]
    field_simp; ring
  · exact div_ne_zero (by norm_num [κ]) (pow_ne_zero _ hm)

#print axioms wrongSignLeaks
#print axioms physicalOutput
#print axioms checkedBranches
#print axioms physicalInteraction
end
end Frontier.Ising.Port
