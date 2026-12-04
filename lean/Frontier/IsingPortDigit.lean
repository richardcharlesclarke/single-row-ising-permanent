import Frontier.IsingPhysicalPorts
import Frontier.IsingRoutedSum

namespace Frontier.Ising.Port
open Frontier.Ising.Assembly
noncomputable section
def phaseAt (η : ℂ) (b : Bool) := κ*(1+ratio η*charSign b)

-- In the full program the two one-wire weights act on the home rails,
-- then the adjacent signed route runs, the physical parity core acts,
-- and the route is reversed. This equality uses the already verified
-- signed-swap semantics, with swap normalization accounted for separately.
theorem homeRailInteraction (η : ℂ) (hm : 1+η≠0) (p q : ℕ) (pq : p<q) (s : State) :
    let a := s.bits (lead p)
    let b := s.bits (lead q)
    let result := roundTrip p q (parityWeight η) s
    (phaseAt η a*phaseAt η b*result.1,result.2) =
      (paperScale η*(if a && b then η^2 else 1),s) := by
  dsimp only
  rw [routedGate _ _ pq]
  cases a : s.bits (lead p) <;> cases b : s.bits (lead q) <;>
    simp [phaseAt,parityWeight,charSign,ratio,paperScale] <;> field_simp <;> ring

def digitPhase (n : ℕ) (k : Fin n.size) := compilerRoot n ^ (2^k.val : ℕ)
theorem digitAllowed (n : ℕ) (k : Fin n.size) :
    digitPhase n k ≠ 0 ∧ 1+digitPhase n k ≠ 0 := by
  have root : IsPrimitiveRoot (compilerRoot n) (2*2^n.size) :=
    Complex.isPrimitiveRoot_exp _ (by positivity)
  have ltPow := Nat.pow_lt_pow_right (a:=2) (by decide) k.isLt
  have small : 2^k.val * 2 < 2*2^n.size := by omega
  refine ⟨pow_ne_zero _ (Complex.exp_ne_zero _),?_⟩
  intro hz
  have bad : digitPhase n k = -1 := by linear_combination hz
  apply root.pow_ne_one_of_pos_of_lt (by positivity) small
  rw [pow_mul]
  change digitPhase n k ^ 2 = 1
  rw [bad]; norm_num

theorem compilerDigitBlock {m n : ℕ} (k : Fin n.size)
    (v : (Fin m → Bool) → Bool → Bool → ℂ) (y : Fin m → Bool) (z a b : Bool) :
    readChannel (z,a,b) (physicalRun (portColumns (digitPhase n k)) (encoded v) y) =
      if z then 0 else paperScale (digitPhase n k) *
        (if a && b then (digitPhase n k)^2 else 1) * v y a b :=
  physicalOutput _ (digitAllowed n k).2 _ _ _ _ _

theorem digitScaleNonzero (n : ℕ) (k : Fin n.size) : paperScale (digitPhase n k) ≠ 0 := by
  have h := digitAllowed n k
  unfold paperScale κ
  exact div_ne_zero (mul_ne_zero (by norm_num) h.1) (pow_ne_zero _ h.2)

#print axioms compilerDigitBlock
#print axioms homeRailInteraction
end
end Frontier.Ising.Port
