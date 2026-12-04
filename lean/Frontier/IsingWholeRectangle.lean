import Frontier.IsingRectangleScale
import Frontier.IsingRectangleSpins
namespace Frontier.Ising.Rectangle
open Complex Frontier.Ising.Port Frontier.Ising.Assembly Finset
noncomputable section

private theorem rowsPositive {n : ℕ} (hn : 0<n) : 1<2*count n+1 := by
  have : 0<count n := by unfold count; positivity
  omega
def fieldRow {n} (hn : 0<n) : Fin (2*count n+1) := ⟨1,rowsPositive hn⟩

-- Fully expanded physical rectangle. The tail has exactly one incoming
-- horizontal bond per row per column; the initial free column has none.
def spinRectangle {n} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) :=
  literal (fieldRow hn) (emitted A).tail

theorem spinRectanglePermanent {n} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) :
    spinRectangle hn A = manuscriptScale n * A.permanent := by
  have cs : C.idle::(emitted A).tail = emitted A := rfl
  have rows : 2*count n+1=height n := by unfold height; omega
  have bound : bounded (2*count n+1) (emitted A).tail := by
    rw [rows]; intro c hc
    apply rectangleFits hn A c
    rw [←cs]; exact List.mem_cons_of_mem _ hc
  rw [spinRectangle,literalTransfer (fieldRow hn) rfl _ bound,cs,rows,←wholeRectangle hn A]
  exact (freeSites (count n) _).symm

theorem scaleNonzero (n : ℕ) : manuscriptScale n ≠ 0 := by
  have κ0 : κ≠0 := by norm_num [κ]
  have ph (k : Fin n.size) : phaseUnit n k ≠ 0 := by
    unfold phaseUnit
    exact div_ne_zero (mul_ne_zero (by norm_num) (digitAllowed n k).1) (pow_ne_zero _ (digitAllowed n k).2)
  have vu (k : Fin n.size) : digitUnit n k ≠ 0 := by
    unfold digitUnit
    split
    · exact mul_ne_zero (by norm_num) I_ne_zero
    · rename_i h
      have ne := mt (specialIff n k).mp h
      have den : 1+(digitPhase n k)^(-2:ℤ)≠0 := by
        intro he; apply ne; unfold special; linear_combination he
      exact div_ne_zero (by norm_num) den
  unfold manuscriptScale
  apply mul_ne_zero
  · have four : (4:ℂ)*I≠0 := mul_ne_zero (by norm_num) I_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))) (pow_ne_zero _ four))
      (pow_ne_zero _ κ0)) (pow_ne_zero _ (by norm_num))
  · exact prod_ne_zero_iff.mpr (fun k _ => mul_ne_zero (pow_ne_zero _ (vu k)) (pow_ne_zero _ (ph k)))

#print axioms spinRectanglePermanent
#print axioms scaleNonzero
end
end Frontier.Ising.Rectangle
