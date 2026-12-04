import Frontier.IsingGadget
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Frontier.Ising.Attack
open Frontier.Ising
noncomputable section

-- β labels the simultaneous spin configuration of all the inactive rows.
-- Each inactive horizontal bond copies its bit; each inactive vertical bond
-- contributes one. The product of the copy constraints is the equality test.
theorem productOfIdleBonds {ι : Type} [Fintype ι] (x y : ι → Bool) :
    (∏ j, (if x j = y j then (1:ℂ) else 0)) = (if x=y then 1 else 0) := by
  classical
  by_cases h : x=y
  · subst y; simp
  · have differs : ∃ j, x j ≠ y j := by
      by_contra! same
      exact h (funext same)
    obtain ⟨j,hj⟩ := differs
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private def physicalStep {β : Type} [Fintype β] [DecidableEq β]
    (h z : ℂ) (v : β → Bool → ℂ) (y : β) (s : Bool) : ℂ :=
  (if s then h else 1) * ∑ x : β, (if x=y then (1:ℂ) else 0) *
    ((if s then z else 1) * v x false + (if s then 1 else z) * v x true)

private def act (A : M) (v : Bool → ℂ) : Bool → ℂ
  | false => A.tl*v false + A.tr*v true
  | true => A.bl*v false + A.br*v true

private theorem act_mul (A B : M) (v : Bool → ℂ) :
    act (mul A B) v = act A (act B v) := by
  funext b; cases b <;> simp [act,mul] <;> ring

-- The rightmost matrix acts first, so reverse the list when reading columns
-- in temporal order. Initial and final amplitudes need not factor across rows.
private def physicalWord {β : Type} [Fintype β] [DecidableEq β] (h : ℂ) :
    List ℂ → (β → Bool → ℂ) → β → Bool → ℂ
  | [], v => v
  | z :: zs, v => physicalStep h z (physicalWord h zs v)

private theorem liftWord {β : Type} [Fintype β] [DecidableEq β]
    (h : ℂ) (zs : List ℂ) (v : β → Bool → ℂ) (y : β) :
    physicalWord h zs v y = act (word h zs) (v y) := by
  induction zs with
  | nil => funext b; cases b <;> simp [physicalWord,word,ident,act,diag]
  | cons z zs ih =>
    rw [word,act_mul,←ih]
    funext b; cases b <;> simp [physicalWord,physicalStep,act,column,field,bond,mul,diag, ite_mul]; ring

theorem hadamardOnCorrelatedRows (h : ℂ) (h0 : h≠0) (h1 : h≠1) (hm : h≠ -1) :
    ∃ zs k, k ≠ 0 ∧ ∀ (β : Type) [Fintype β] [DecidableEq β] (v : β → Bool → ℂ) (y : β),
      physicalWord h zs v y false = k*(v y false+v y true) ∧
      physicalWord h zs v y true = k*(v y false-v y true) := by
  obtain ⟨zs,k,hk,he⟩ := hadamardReachable h h0 h1 hm
  refine ⟨zs,k,hk,?_⟩
  intro β _ _ v y
  rw [liftWord,he]
  constructor <;> simp [sm,act,H] <;> ring

-- The normalized h=2 exporter appends these seven chronological columns
-- after each bare bond. The input u is arbitrary, including correlations
-- created by the preceding horizontal or vertical bond on any other row.
theorem normalizedFieldCancellation {β : Type} [Fintype β] [DecidableEq β]
    (u : β → Bool → ℂ) (y : β) (b : Bool) :
    physicalWord 2 [3, -3/4, 1/3, 0, 3, -3/4, 1/3]
      (fun y b => (if b then 2 else 1)*u y b) y b = (448/9)*u y b := by
  have exactWord : word 2 [3, -3/4, 1/3, 0, 3, -3/4, 1/3] = diag (448/9) (224/9) := by
    ext <;> norm_num [word,column,mul,field,bond,diag,ident]
  have lifted := congrFun (liftWord 2 [3, -3/4, 1/3, 0, 3, -3/4, 1/3]
    (fun (y : β) (b : Bool) => (if b then 2 else 1)*u y b) y) b
  rw [lifted,exactWord]
  cases b <;> simp [act,diag] <;> ring

#print axioms normalizedFieldCancellation

-- The special adjustable edge joins two freely summed unfielded spins.
-- Leaving it neutral would retain the scale C. Using the proposed weight
-- gives back the original polynomial value for every nonzero C.
theorem padding (C P : ℂ) (hC : C≠0) :
    (C*P/4) * (1 + (2/C-1) + (2/C-1) + 1) = P := by field_simp; ring

#print axioms hadamardOnCorrelatedRows
end
end Frontier.Ising.Attack
