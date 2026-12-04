import Frontier.IsingRectangleEnds
namespace Frontier.Ising.Rectangle
open Frontier.Ising.Port Frontier.Ising.Assembly Finset
noncomputable section

-- Replacing one closing (1,0) vertical bond by (1,1) leaves all seven
-- field cancellations in that packet intact. Only the following mask changes.
def neutralized {b} (p : Fin b) (s : Config) :=
  ∏ j : Fin b, if j=p then 1 else matchSpin (atPair s (lead j.val))

theorem neutralClosing {b} (p : Fin b) (x : Fin b → Bool) :
    freeSum b (fun s => neutralized p s*signedMode (1+2*b) (rails x) s) =
      if x p then 0 else (2:ℂ)^(b+2) := by
  let f := fun (j : Fin b) (l r : Bool) => (if j=p then (1:ℂ) else matchSpin (l,r))*ch (x j) (x j) (l,r)
  have read (z : Bool) (l r : Fin b → Bool) :
      let s := (fullRails z l r).bits
      neutralized p s * signedMode (1+2*b) (rails x) s = ∏ j, f j (l j) (r j) := by
    simp only [neutralized,encodedMode,atPair,firstRail,secondRail,←prod_mul_distrib,f]
  have localSum (j : Fin b) : (∑ l : Bool, ∑ r : Bool, f j l r) =
      2*(if j=p then (if x p then 0 else 2) else 1) := by
    by_cases hj : j=p
    · subst j; cases he : x p <;> norm_num [f,he,ch,charSign,matchSpin,Fintype.sum_bool]
    · cases he : x j <;> norm_num [f,hj,he,ch,charSign,matchSpin,Fintype.sum_bool]
  have prodSum : (∑ l : Fin b → Bool, ∑ r : Fin b → Bool, ∏ j, f j (l j) (r j)) =
      (2:ℂ)^b*(if x p then 0 else 2) := by
    have inner (l : Fin b → Bool) :
        (∑ r : Fin b → Bool, ∏ j, f j (l j) (r j)) = ∏ j, ∑ t : Bool, f j (l j) t :=
      (Fintype.prod_sum (fun (j : Fin b) (t : Bool) => f j (l j) t)).symm
    simp_rw [inner]
    rw [←Fintype.prod_sum (fun (j : Fin b) (t : Bool) => ∑ u : Bool, f j t u)]
    simp_rw [localSum]
    rw [prod_mul_distrib]
    simp
  unfold freeSum
  simp only [read,prodSum]
  cases x p <;> simp [pow_succ]; ring
#print axioms neutralClosing
end
end Frontier.Ising.Rectangle
