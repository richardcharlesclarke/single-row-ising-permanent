import Frontier.IsingSympyRules
import Frontier.IsingBondBranches

namespace Frontier.Ising.Sympy
open Frontier.Ising.Local.Branches Frontier.Ising.Rectangle Frontier.Ising.Port

private theorem readCoefficient (q : ℚ) : expForm q = expRules q := rfl

theorem rationalTimesInteger (q : ℚ) (e : ℤ) : timesInteger q e = q*(e:ℚ) := by
  unfold timesInteger
  dsimp only
  split_ifs with h
  · have h₁ := Int.gcd_dvd_left e (q.den : ℤ)
    have h₂ := Int.gcd_dvd_right e (q.den : ℤ)
    rw [Int.cast_div_charZero (dvd_mul_of_dvd_right h₁ q.num),Int.cast_div_charZero h₂]
    have nz : ((Int.gcd e (q.den:ℤ)):ℚ) ≠ 0 := by exact_mod_cast (show Int.gcd e (q.den:ℤ) ≠ 0 by omega)
    push_cast
    rw [div_div_div_cancel_right₀ nz]
    conv_rhs => rw [←Rat.num_div_den q]
    ring
  · push_cast
    conv_rhs => rw [←Rat.num_div_den q]
    ring

private theorem expPos {q : ℚ} (lo : 0<q) (hi : q<1/2) : expForm q = .held q := by
  have a : ⌊2*q⌋ = 0 := Int.floor_eq_iff.mpr (by constructor <;> push_cast <;> linarith)
  have b : ⌊q/2⌋ = 0 := Int.floor_eq_iff.mpr (by constructor <;> push_cast <;> linarith)
  have c : ¬integerQ (2*q) := by simp [integerQ,a,lo.ne']
  simp [readCoefficient,expRules,c,modTwo,b,show ¬q>1 by linarith]

private theorem expNeg {q : ℚ} (lo : -(1/2)<q) (hi : q<0) : expForm q = .held q := by
  have a : ⌊2*q⌋ = -1 := Int.floor_eq_iff.mpr (by constructor <;> push_cast <;> linarith)
  have b : ⌊q/2⌋ = -1 := Int.floor_eq_iff.mpr (by constructor <;> push_cast <;> linarith)
  have c : ¬integerQ (2*q) := by unfold integerQ; rw [a]; push_cast; linarith
  have e : q - 2 * (-1:ℚ) > 1 := by linarith
  simp only [readCoefficient,expRules,c,ite_false,modTwo,b,Int.cast_neg,Int.cast_one,e,ite_true]
  ring_nf
  simp

def unit (d : ℕ) : ℚ := 1 / 2^d
private theorem unitStep (d : ℕ) : unit (d+1) = unit d / 2 := by
  simp [unit,pow_succ]; ring
private theorem small (d : ℕ) : 0 < unit (d+2) ∧ unit (d+2) < 1/2 := by
  have h : (1:ℚ) ≤ 2^d := one_le_pow₀ (by norm_num)
  unfold unit
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num),pow_add]
    norm_num; linarith

def positive : ℕ → Form | 0 => .i | g+1 => .held (unit (g+2))
def negative : ℕ → Form | 0 => .minusI | g+1 => .held (-unit (g+2))

private theorem half : expForm (1/2) = .i := by
  norm_num [readCoefficient,expRules,integerQ,evenQ,oddQ]
private theorem negHalf : expForm (-(1/2)) = .minusI := by
  norm_num [readCoefficient,expRules,integerQ,evenQ,oddQ]
theorem posShape (g : ℕ) : expForm (unit (g+1)) = positive g := by
  cases g with
  | zero => exact half
  | succ g => exact expPos (small g).1 (small g).2

theorem negShape (g : ℕ) : expForm (-unit (g+1)) = negative g := by
  cases g with
  | zero => exact negHalf
  | succ g => exact expNeg (neg_lt_neg (small g).2) (neg_lt_zero.mpr (small g).1)

theorem rootShape (g : ℕ) : root (g+1) = positive g := by
  unfold root
  push_cast
  convert posShape g using 2
  unfold unit
  field_simp

theorem digitShape (g k : ℕ) : eta (g+1+k) k = positive g := by
  cases k with
  | zero => simp [eta,power,rootShape]
  | succ k =>
    unfold eta
    rw [show g+1+(k+1) = (g+k+1)+1 by omega, rootShape]
    have hn : (2:ℕ)^(k+1) ≠ 1 := ne_of_gt (one_lt_pow₀ (by decide) (by omega))
    have lifted : (((2:ℕ)^(k+1):ℕ):ℤ) ≠ 1 := by exact_mod_cast hn
    change power (.held (unit (g+k+2))) (((2:ℕ)^(k+1):ℕ):ℤ) = positive g
    rw [power, ite_eq_right lifted]
    simp only [rationalTimesInteger]
    push_cast
    rw [←posShape]
    congr 1
    rw [show g+k+2 = (g+1)+(k+1) by omega]
    unfold unit
    rw [pow_add]
    field_simp

theorem parityShape (g k : ℕ) : parity (g+1+k) k = negative g := by
  rw [parity,digitShape]
  cases g with
  | zero => decide
  | succ g => simpa [positive,power,rationalTimesInteger] using negShape (g+1)

def offsetShape : ℕ → Form | 0 => .minusOne | g+1 => negative g
theorem offsetForm (g k : ℕ) : offset (g+1+k) k = offsetShape g := by
  rw [offset,digitShape]
  cases g with
  | zero => decide
  | succ g =>
    change power (.held (unit (g+2))) (-2) = negative g
    rw [←negShape]
    simp only [power,show (-2:ℤ) ≠ 1 by decide,ite_false,rationalTimesInteger,Int.cast_neg,Int.cast_ofNat]
    rw [unitStep (g+1)]
    ring_nf

private theorem widthDecisions (d j : ℕ) (hj : j<d) :
    zeroAfter (1/2) (offset d j) = some (decide (j+1=d)) ∧
    zeroAfter (1/2) (eta d j) = some false ∧
    zeroAfter (1/4) (parity d j) = some false := by
  let g := d - (j+1)
  have e : d = g+1+j := by dsimp [g]; omega
  rw [e,offsetForm,digitShape,parityShape]
  cases g with
  | zero => simp [zeroAfter,parts,offsetShape,negative,positive,Nat.add_comm]
  | succ g =>
    have h : j+1 ≠ g+1+1+j := by omega
    cases g <;> simp_all [zeroAfter,parts,offsetShape,negative,positive]

theorem sourceDecisions (n : ℕ) (k : Fin n.size) :
    zeroAfter (1/2) (offset n.size k.val) = some (decide (k.val+1=n.size)) ∧
    zeroAfter (1/2) (eta n.size k.val) = some false ∧
    zeroAfter (1/4) (parity n.size k.val) = some false := widthDecisions _ _ k.isLt

-- At the only mathematically zero guard, no generic symbolic-addition
-- rule is required. The two reflected integer operations and multiplication
-- by SymPy Half reach Python's integer equality for both source tests.
theorem everyTrueGuard (n : ℕ) (k : Fin n.size)
    (zero : (1 + special n k) * (1/2:ℂ) = 0) :
    offset n.size k.val = .minusOne ∧ literalTests (-1) = (some true,some false) := by
  have top := (offsetGuard n k).mp zero
  have h := offsetForm 0 k.val
  simp only [Nat.zero_add,offsetShape] at h
  exact ⟨by simpa only [Nat.add_comm 1 k.val,top] using h,by decide⟩

-- Agreement with the exact complex-value condition from the rectangle proof.
theorem matchesMath (n : ℕ) (k : Fin n.size) :
    (zeroAfter (1/2) (offset n.size k.val) = some true ↔
      (1 + special n k) * (1/2:ℂ) = 0) ∧
    (zeroAfter (1/2) (eta n.size k.val) = some false ∧ 1+digitPhase n k ≠ 0) ∧
    (zeroAfter (1/4) (parity n.size k.val) = some false ∧ 1+(digitPhase n k)⁻¹ ≠ 0) := by
  obtain ⟨a,b,c⟩ := sourceDecisions n k
  obtain ⟨f,h⟩ := phaseGuards n k
  exact ⟨by rw [offsetGuard,a]; simp,⟨b,f⟩,c,h⟩

#print axioms everyTrueGuard
#print axioms matchesMath
end Frontier.Ising.Sympy
