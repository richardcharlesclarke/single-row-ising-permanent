import Frontier.IsingRectangleWords
namespace Frontier.Ising.Rectangle
open Complex Frontier.Ising.Port Frontier.Ising.Assembly Finset
noncomputable section
abbrev Config := ℕ → Bool
abbrev Amp := Config → ℂ
def toggle (r : ℕ) (s : Config) : Config := Function.update s r (!s r)
@[simp] theorem toggleHere (r : ℕ) (s : Config) : toggle r s r = !(s r) := by simp [toggle]
theorem toggleAway {j r : ℕ} (h : j ≠ r) (s : Config) : toggle r s j = s j := by simp [toggle,h]
@[simp] theorem toggleTwice (r : ℕ) (s : Config) : toggle r (toggle r s) = s := by
  funext j; by_cases e : j=r <;> simp [toggle,e]
inductive C | idle | H (r : ℕ) (z : ℂ) | V (r : ℕ) (z : ℂ)
def base : C → Amp → Amp
  | .idle,u => u
  | .H r z,u => fun s => u s+z*u (toggle r s)
  | .V r z,u => fun s => (if s r=s (r+1) then 1 else z)*u s
def phys (b : C) (u : Amp) (s : Config) := (if s 1 then 2 else 1)*base b u s
def runCols (cs : List C) (u : Amp) := cs.foldl (fun w b => phys b w) u
def packet (b : C) := b::([1/3,-3/4,3,0,1/3,-3/4,3] : List ℂ).map (C.H 1)
theorem packetEq (b : C) (u : Amp) :
    runCols (packet b) u = fun s => κ*base b u s := by
  funext s
  exact fieldPacket (fun t : Config => t 1) (toggle 1) (toggleHere 1) (toggleTwice 1) (base b u) s

theorem runAppend (xs ys : List C) (u : Amp) : runCols (xs++ys) u = runCols ys (runCols xs u) :=
  List.foldl_append
theorem runScale (xs : List C) (c : ℂ) (u : Amp) :
    runCols xs (fun s => c*u s) = fun s => c*runCols xs u s := by
  induction xs generalizing u with
  | nil => rfl
  | cons b bs ih =>
    have move : phys b (fun s => c*u s) = fun s => c*phys b u s := by
      funext s; cases b <;> dsimp only [phys,base] <;> ring
    change runCols bs (phys b _) = _
    rw [move,ih]; rfl
theorem runSum {ι : Type} (xs : List C) (us : ι → Amp) (f : Finset ι) :
    runCols xs (fun s => ∑ i ∈ f, us i s) = fun s => ∑ i ∈ f, runCols xs (us i) s := by
  induction xs generalizing us with
  | nil => rfl
  | cons b bs ih =>
    have move : phys b (fun s => ∑ i ∈ f, us i s) = fun s => ∑ i ∈ f, phys b (us i) s := by
      funext s; cases b <;> simp only [phys,base,mul_add,mul_sum,sum_add_distrib]
    change runCols bs (phys b _) = _
    rw [move,ih]; rfl

def piece (k s : Config) (r : ℕ) := charSign (k r && s r)
def mode (h : ℕ) (k : Config) (s : Config) := ∏ r ∈ range h, piece k s r
def rest (h : ℕ) (active : Finset ℕ) (k : Config) (s : Config) :=
  ∏ r ∈ range h \ active, piece k s r
theorem restFixed {h j} {active : Finset ℕ} (hj : j∈active) (k s : Config) :
    rest h active k (toggle j s) = rest h active k s := by
  unfold rest
  apply prod_congr rfl; intro r hr
  have ne : r≠j := by rintro rfl; exact (mem_sdiff.mp hr).2 hj
  simp [piece,toggleAway ne]
theorem restMode {h} {active : Finset ℕ} (ha : active ⊆ range h) (k s : Config) :
    rest h active k s * (∏ r ∈ active, piece k s r) = mode h k s := prod_sdiff ha

def pairSites (r : ℕ) : Finset ℕ := {r,r+1}
def atPair (s : Config) (r : ℕ) : Two := (s r,s (r+1))
def lifted (r : ℕ) : E → C
  | .h₀ z => .H r z
  | .h₁ z => .H (r+1) z
  | .v z => .V r z
def twoCols (r : ℕ) (es : List E) := es.flatMap (fun e => packet (lifted r e))

theorem factorPair {h r} (hr : r+1<h) (k : Config) :
    mode h k = fun s => rest h (pairSites r) k s*ch (k r) (k (r+1)) (atPair s r) := by
  funext s
  have mem : pairSites r ⊆ range h := by intro j hj; simp [pairSites] at hj; rcases hj with rfl|rfl <;> simp <;> omega
  simpa [pairSites,piece,atPair,ch,show r ≠ r+1 by omega] using (restMode mem k s).symm

theorem pairRun (h r : ℕ) (k : Config) (es : List E) (w : W) :
    runCols (twoCols r es) (fun s => rest h (pairSites r) k s*w (atPair s r)) =
    fun s => κ^es.length*(rest h (pairSites r) k s*word es w (atPair s r)) := by
  induction es generalizing w with
  | nil => simp [twoCols,runCols,word]
  | cons e es ih =>
    have a : r ∈ pairSites r := by simp [pairSites]
    have b : r+1 ∈ pairSites r := by simp [pairSites]
    have step : base (lifted r e) (fun s => rest h (pairSites r) k s*w (atPair s r)) =
        fun s => rest h (pairSites r) k s*act e w (atPair s r) := by
      funext s; cases e <;> simp only [lifted,base,act,atPair,toggleHere,restFixed a,restFixed b,
        toggleAway (show r+1 ≠ r by omega),toggleAway (show r ≠ r+1 by omega)] <;> ring
    change runCols (packet (lifted r e) ++ twoCols r es) _ = _
    rw [runAppend,packetEq,step,runScale,ih]
    funext s; simp only [List.length_cons,pow_succ,word,List.foldl_cons]; ring

def signedMode (h : ℕ) (k : State) : Amp := fun s => charSign k.negative * mode h k.bits s
theorem swapMode {h r} (hr : r+1<h) (k : State) :
    runCols (twoCols r swapEdges) (signedMode h k) =
    fun s => (8*κ^8)*signedMode h (swapAt r k) s := by
  unfold signedMode
  rw [runScale,factorPair hr k.bits,pairRun,swapExact,factorPair hr (swapAt r k).bits]
  have same (s : Config) : rest h (pairSites r) (swapAt r k).bits s = rest h (pairSites r) k.bits s := by
    apply prod_congr rfl; intro j hj
    have he := (mem_sdiff.mp hj).2
    simp only [pairSites,mem_insert,mem_singleton,not_or] at he
    simp [piece,swapAt,he.1,he.2]
  funext s; dsimp only; rw [same]; simp only [swapAt,ite_true,Nat.add_one_ne_self,ite_false]
  cases k.negative <;> cases k.bits r <;> cases k.bits (r+1) <;>
    simp [swapEdges,charSign] <;> ring

def swapPath (xs : List ℕ) := xs.flatMap (fun r => twoCols r swapEdges)
theorem pathMode {h} (xs : List ℕ) (safe : ∀ r ∈ xs, r+1<h) (k : State) :
    runCols (swapPath xs) (signedMode h k) = fun s =>
    (8*κ^8)^xs.length * signedMode h (run xs k) s := by
  induction xs generalizing k with
  | nil => simp [swapPath,runCols,run]
  | cons r rs ih =>
    change runCols (twoCols r swapEdges ++ swapPath rs) _ = _
    rw [runAppend,swapMode (safe _ (by simp)),runScale,ih (fun j hj => safe _ (by simp [hj]))]
    funext s; simp only [List.length_cons,pow_succ,run,List.foldl_cons]; ring
end
end Frontier.Ising.Rectangle
