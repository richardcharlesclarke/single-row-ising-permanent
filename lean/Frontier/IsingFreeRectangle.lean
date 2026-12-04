import Frontier.IsingBoundary
import Mathlib.Algebra.BigOperators.Fin

namespace Frontier.Ising.Assembly
open Finset
noncomputable section
variable {C : Type} [Fintype C]

-- Absorb one physical column at a time, retaining the entire frontier spin
-- configuration. At the last column, sum over every possible boundary state.
def transfer : (w : ℕ) → (C → ℂ) → (Fin w → C → C → ℂ) → ℂ
  | 0, first, _ => ∑ x, first x
  | w+1, first, edge => transfer w (fun b => ∑ a, first a * edge 0 a b)
      (fun i => edge i.succ)

private theorem pathSum (w : ℕ) (first : C → ℂ) (edge : Fin w → C → C → ℂ) :
    (∑ x : Fin (w+1) → C, first (x 0) * ∏ i, edge i (x i.castSucc) (x i.succ)) =
    transfer w first edge := by
  induction w generalizing first with
  | zero =>
    simpa [transfer] using ((Equiv.funUnique (Fin 1) C).sum_comp first)
  | succ w ih =>
    let e := Fin.consEquiv (fun _ : Fin (w+2) => C)
    rw [←e.sum_comp, Fintype.sum_prod_type, transfer,←ih,Finset.sum_comm]
    apply sum_congr rfl; intro tail _
    rw [Finset.sum_mul]
    apply sum_congr rfl; intro a _
    rw [Fin.prod_univ_succ]
    simp [e,Fin.consEquiv_apply,mul_assoc]

private abbrev Spins (h : ℕ) := Fin (h+1) → Bool
private def bond (z : ℂ) (a b : Bool) := if a=b then 1 else z

def columnWeight {h} (field : Fin (h+1)) (fugacity : ℂ) (vertical : Fin h → ℂ)
    (x : Spins h) :=
  (if x field then fugacity else 1) * ∏ i, bond (vertical i) (x i.castSucc) (x i.succ)

def horizontalWeight {h} (horizontal : Fin (h+1) → ℂ) (x y : Spins h) :=
  ∏ i, bond (horizontal i) (x i) (y i)

-- Free square or rectangle: each horizontal and vertical bond occurs once,
-- and there is one fugacity per occupied site of the specified field row.
def freeRectangle {h w : ℕ} (field : Fin (h+1)) (fugacity : ℂ)
    (V : Fin (w+1) → Fin h → ℂ) (H : Fin w → Fin (h+1) → ℂ) :=
  ∑ x : Fin (w+1) → Spins h, columnWeight field fugacity (V 0) (x 0) *
    ∏ i, (horizontalWeight (H i) (x i.castSucc) (x i.succ) *
          columnWeight field fugacity (V i.succ) (x i.succ))

theorem freeRectangleTransfer {h w : ℕ} (field : Fin (h+1)) (fugacity : ℂ)
    (V : Fin (w+1) → Fin h → ℂ) (H : Fin w → Fin (h+1) → ℂ) :
    freeRectangle field fugacity V H =
    transfer w (columnWeight field fugacity (V 0))
      (fun i x y => horizontalWeight (H i) x y * columnWeight field fugacity (V i.succ) y) :=
  pathSum (C:=Spins h) w (columnWeight field fugacity (V 0))
    (fun i x y => horizontalWeight (H i) x y * columnWeight field fugacity (V i.succ) y)

#print axioms freeRectangleTransfer
end
end Frontier.Ising.Assembly
