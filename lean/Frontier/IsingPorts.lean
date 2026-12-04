import Frontier.IsingGadget

namespace Frontier.Ising.Attack
open Frontier.Ising

-- The encoded basis |00>,|11>. The physical variable edge in the occupation
-- basis contributes ((1+x)I+(1-x)X)/2, including its normalization.
theorem literalVariable (x : ℂ) :
    mul (mul H (⟨(1+x)/2,(1-x)/2,(1-x)/2,(1+x)/2⟩ : M)) H =
    sm 2 (diag 1 x) := by
  ext <;> simp [H,mul,sm,diag] <;> ring

private def bitWeight (η : ℂ) (b : Bool) := if b then η else 1

theorem pairPhase (ω : ℂ) (hn : ω ≠ 0) :
    ∃ η : ℂ, η ≠ 0 ∧ η ≠ -1 ∧ η^2=ω ∧ ∀ a b : Bool,
      bitWeight η a * bitWeight η b * bitWeight η⁻¹ (xor a b) =
      bitWeight ω (a && b) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq ω (by decide : 0<2)
  have usable : ∃ η : ℂ, η ≠ -1 ∧ η^2=ω := by
    by_cases h : r = -1
    · refine ⟨1,by norm_num,?_⟩
      simpa [h] using hr
    · exact ⟨r,h,hr⟩
  obtain ⟨η,hm,he⟩ := usable
  have hη : η ≠ 0 := by intro h; apply hn; rw [←he,h]; norm_num
  refine ⟨η,hη,hm,he,?_⟩
  intro a b; cases a <;> cases b <;> simp [bitWeight,hη,←he,pow_two]

-- Routing convention: basis state s moves to π(s) with sign ε(s).
-- Unrouting a diagonal operation multiplies by the *same* sign again.
theorem signedRoundTrip {α : Type} (π : α ≃ α) (ε : α → ℂ)
    (sign : ∀ s, ε s = 1 ∨ ε s = -1) (gate input : α → ℂ) (s : α) :
    ε s * (gate (π s) * (ε s * input (π.symm (π s)))) = gate (π s) * input s := by
  rcases sign s with h|h <;> simp [h]

-- On the full three-spin basis Z⊗Z⊗Z is the product of the three signs.
-- Substituting the free spectator's zero-state sign leaves the two data
-- signs; no assumption on the joint amplitudes of the two data spins.
theorem spectator (t : ℂ) (v : Bool → Bool → ℂ) (a b : Bool) :
    (1 + t * bitWeight (-1) false * bitWeight (-1) a * bitWeight (-1) b) * v a b =
      (1 + t * bitWeight (-1) (xor a b)) * v a b := by
  cases a <;> cases b <;> simp [bitWeight]

#print axioms literalVariable
#print axioms pairPhase
end Frontier.Ising.Attack
