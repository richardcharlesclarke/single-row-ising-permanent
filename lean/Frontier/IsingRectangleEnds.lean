import Frontier.IsingRectangleTransfer
namespace Frontier.Ising.Rectangle
open Complex Frontier.Ising.Port Frontier.Ising.Assembly Finset
noncomputable section
def pairs (b : ℕ) := (List.ofFn (fun i : Fin b => lead i.val))
def endCols (b : ℕ) := (pairs b).flatMap (fun r => packet (.V r 0))
def mask (b : ℕ) (s : Config) := ∏ i : Fin b, matchSpin (atPair s (lead i.val))

theorem endActs (b : ℕ) (u : Amp) :
    runCols (endCols b) u = fun s => κ^b * mask b s * u s := by
  have recWord (xs : List ℕ) (v : Amp) :
      runCols (xs.flatMap (fun r => packet (.V r 0))) v = fun s =>
      κ^xs.length * (xs.map (fun r => matchSpin (atPair s r))).prod * v s := by
    induction xs generalizing v with
    | nil => simp [runCols]
    | cons r xs ih =>
      simp only [List.flatMap_cons,runAppend,packetEq,ih,List.length_cons,List.map_cons,List.prod_cons]
      funext s; simp only [atPair,matchSpin,base,pow_succ]; ring
  simpa [endCols,pairs,mask,List.map_ofFn,Function.comp_def,List.prod_ofFn] using recWord (pairs b) u

theorem splitPairs (b : ℕ) (k s : Config) :
    mode (1+2*b) k s = piece k s 0 *
      ∏ i : Fin b, ch (k (lead i.val)) (k (lead i.val+1)) (atPair s (lead i.val)) := by
  induction b with
  | zero => simp [mode]
  | succ b ih =>
    rw [Fin.prod_univ_castSucc]
    have h : 1+2*(b+1) = (1+2*b)+1+1 := by omega
    rw [h]; unfold mode at ih ⊢
    rw [prod_range_succ,prod_range_succ,ih]
    simp only [Fin.val_castSucc,Fin.val_last,atPair,ch,lead,piece]; ring

theorem railRead {b} (x : Fin b → Bool) (p : Fin b) :
    (rails x).bits (lead p.val) = x p ∧ (rails x).bits (lead p.val+1) = x p := by
  rw [←equalRails x]; exact ⟨firstRail ..,secondRail ..⟩

theorem encodedMode {b} (x : Fin b → Bool) (s : Config) :
    signedMode (1+2*b) (rails x) s = ∏ p : Fin b, ch (x p) (x p) (atPair s (lead p.val)) := by
  simp only [signedMode,splitPairs,(railRead x _).1,(railRead x _).2]
  simp [rails,piece,charSign]

theorem opening (b : ℕ) (s : Config) :
    mask b s = (1/2:ℂ)^b * ∑ x : Fin b → Bool, signedMode (1+2*b) (rails x) s := by
  simp only [encodedMode,mask,endProjector,div_eq_inv_mul,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [Fintype.prod_sum]; simp

def freeSum (b : ℕ) (u : Amp) :=
  ∑ spec : Bool, ∑ l : Fin b → Bool, ∑ r : Fin b → Bool, u (fullRails spec l r).bits

theorem freeMask {b} (x : Fin b → Bool) (z : Bool) (l r : Fin b → Bool) :
    let s := (fullRails z l r).bits
    mask b s*signedMode (1+2*b) (rails x) s = if l=r then 1 else 0 := by
  dsimp only
  simp only [mask,matchSpin,atPair,firstRail,secondRail,encodedMode,Attack.productOfIdleBonds]
  by_cases he : l=r
  · subst r
    have one (a t : Bool) : ch a a (t,t)=1 := by cases a <;> cases t <;> norm_num [ch,charSign]
    simp [one]
  · simp [he]

theorem closing {b} (x : Fin b → Bool) :
    freeSum b (fun s => mask b s*signedMode (1+2*b) (rails x) s) = (2:ℂ)^(b+1) := by
  simp only [freeSum,freeMask]
  simp [pow_succ]; ring

#print axioms opening
#print axioms closing
end
end Frontier.Ising.Rectangle
