import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Ising v3, field gadget and normalization appendix. Four fields are
ordinary entries of a two-by-two matrix, listed in row-major order. -/
namespace Frontier.Ising
@[ext] structure M where
  tl : ℂ
  tr : ℂ
  bl : ℂ
  br : ℂ

def mul (u v : M) : M :=
  ⟨u.tl*v.tl+u.tr*v.bl, u.tl*v.tr+u.tr*v.br,
   u.bl*v.tl+u.br*v.bl, u.bl*v.tr+u.br*v.br⟩
def diag (a b : ℂ) : M := ⟨a,0,0,b⟩
def bond (a : ℂ) : M := ⟨1,a,a,1⟩
def field (h : ℂ) := diag 1 h
def column (h a : ℂ) := mul (field h) (bond a)
def block (h a : ℂ) : M :=
  let minus := column h (-a)
  let plus := column h a
  mul (mul (mul minus minus) (field h)) (mul plus plus)
def scalar (h : ℂ) := h*(1+h)^4

theorem cancellation (h a : ℂ) (ha : h*(1-a^2)=(1+h)^2) :
    mul (block h a) (field h) = diag (scalar h) (scalar h) := by
  ext <;> simp only [mul, block, column, field, diag, bond, scalar]
  · linear_combination (-a^2*h+h^3+3*h^2+2*h-1)*ha
  · linear_combination (a*h*(h-1)*(h+1))*ha
  · linear_combination (-a*h*(h-1)*(h+1))*ha
  · linear_combination (-h*(a^2*h^2+h^3-2*h^2-3*h-1))*ha

-- Existence and nonzero scale prevent a vacuous or zero-matrix "cancellation".
theorem realizable (h : ℂ) (h0 : h ≠ 0) (hm : h ≠ -1) :
    ∃ a, h*(1-a^2)=(1+h)^2 ∧ scalar h ≠ 0 ∧
      mul (block h a) (field h) = diag (scalar h) (scalar h) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (1-(1+h)^2/h) (by decide : 0 < 2)
  have hrel : h*(1-a^2)=(1+h)^2 := by rw [ha]; field_simp; ring
  have hs : 1+h ≠ 0 := by intro hn; exact hm (by linear_combination hn)
  exact ⟨a,hrel,mul_ne_zero h0 (pow_ne_zero _ hs),cancellation h a hrel⟩

-- Negative control: at allowed strength h=2 every valid choice of bond gives
-- 162 on each diagonal. Dropping the leading h gives 81 and fails.
theorem missingFactorFails (a : ℂ) (ha : 2*(1-a^2)=(1+2)^2) :
    mul (block 2 a) (field 2) ≠ diag ((1+2)^4) ((1+2)^4) := by
  rw [cancellation 2 a ha]
  intro wrong
  have := congrArg M.tl wrong
  norm_num [diag, scalar] at this

#print axioms realizable
#print axioms missingFactorFails
-- Independent entry-point from the paper's spin weights. The horizontal
-- bond is 1 on agreement and z on disagreement. The arrival field is h
-- on spin one. The five added columns have bonds +a,+a,0,-a,-a.
private def spinStep (h z : ℂ) (previous : Bool → ℂ) (arrival : Bool) : ℂ :=
  (if arrival then h else 1) *
    ((if arrival = false then 1 else z) * previous false +
     (if arrival = true then 1 else z) * previous true)

private def applyM (m : M) (v : Bool → ℂ) : Bool → ℂ
  | false => m.tl * v false + m.tr * v true
  | true => m.bl * v false + m.br * v true

private theorem step_eq (h z : ℂ) (v : Bool → ℂ) :
    spinStep h z v = applyM (column h z) v := by
  funext i; cases i <;> simp [spinStep, applyM, column, mul, field, diag, bond] <;> ring

private theorem compose (u v : M) (w : Bool → ℂ) :
    applyM u (applyM v w) = applyM (mul u v) w := by
  funext i; cases i <;> simp [applyM, mul] <;> ring

theorem spinCancellation (h : ℂ) (h0 : h ≠ 0) (hm : h ≠ -1) :
    ∃ a, scalar h ≠ 0 ∧ ∀ input : Bool → ℂ, ∀ output : Bool,
      ([(a : ℂ),a,0,-a,-a].foldl (fun v z => spinStep h z v)
        (fun i => (if i then h else 1) * input i)) output = scalar h * input output := by
  obtain ⟨a, _, hn, hc⟩ := realizable h h0 hm
  refine ⟨a,hn,fun input out => ?_⟩
  have initial : (fun i : Bool => (if i then h else 1) * input i) = applyM (field h) input := by
    funext i; cases i <;> simp [applyM, field, diag]
  have idle : column h 0 = field h := by ext <;> simp [column, mul, bond, field, diag]
  have assoc (u v w : M) : mul u (mul v w) = mul (mul u v) w := by
    ext <;> simp [mul] <;> ring
  simp only [List.foldl_cons, List.foldl_nil, initial, step_eq, compose, idle]
  unfold block at hc
  simp only [assoc] at hc ⊢
  rw [hc]
  cases out <;> simp [applyM, diag]

#print axioms spinCancellation
end Frontier.Ising
