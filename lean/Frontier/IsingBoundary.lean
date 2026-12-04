import Frontier.Ising
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The auxiliary-spin identity used on the easy side, directly from free
spin sums for any edge list. Planarity of the enlarged boundary graph and
the Pfaffian algorithm are separate geometric and algorithmic ingredients. -/
namespace Frontier.Ising.Boundary
open Finset
noncomputable section
variable {V : Type}

def w (z : ℂ) (a b : Bool) := if a=b then 1 else z
def bonds (edges : List (V × V × ℂ)) (s : V → Bool) :=
  (edges.map fun (u,v,z) => w z (s u) (s v)).prod
def spokes (row : List V) (h : ℂ) (g : Bool) (s : V → Bool) :=
  (row.map fun v => w h (s v) g).prod

private def flip : (V → Bool) ≃ (V → Bool) where
  toFun s := fun v => !(s v)
  invFun s := fun v => !(s v)
  left_inv s := by funext v; simp
  right_inv s := by funext v; simp

private theorem flipBonds (edges : List (V × V × ℂ)) (s : V → Bool) :
    bonds edges (flip s) = bonds edges s := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u,v,z⟩ := e
    change w z (!(s u)) (!(s v)) * bonds es (flip s) = _
    rw [ih]; simp [bonds,w]

private theorem flipSpokes (row : List V) (h : ℂ) (s : V → Bool) :
    spokes row h true (flip s) = spokes row h false s := by
  induction row with
  | nil => rfl
  | cons v vs ih =>
    change w h (!(s v)) true * spokes vs h true (flip s) = _
    rw [ih]; cases hs : s v <;> simp [spokes,hs,w]

theorem freeAuxiliarySpin [Fintype V] [DecidableEq V] (edges : List (V × V × ℂ)) (row : List V) (h : ℂ) :
    (∑ g : Bool, ∑ s : V → Bool, bonds edges s * spokes row h g s) =
    2 * ∑ s : V → Bool, bonds edges s * spokes row h false s := by
  have swap := (flip (V := V)).sum_comp (fun s => bonds edges s * spokes row h true s)
  simp only [flipBonds,flipSpokes] at swap
  rw [Fintype.sum_bool, ←swap]; ring

#print axioms freeAuxiliarySpin
end
end Frontier.Ising.Boundary
