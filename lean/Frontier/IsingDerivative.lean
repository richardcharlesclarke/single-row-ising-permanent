import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace IsingGradient

/-- Recovery and additive error propagation for a disconnected component. -/
theorem recover (f c : ℝ → ℝ) (x u v : ℝ)
    (hf : HasDerivAt f u x) (hc : HasDerivAt c v x) (hv : v ≠ 0) :
    (deriv (fun t => c t * f t) x - c x * u) / v = f x := by
  have hp := (hc.mul hf).deriv
  change deriv (fun t => c t * f t) x = _ at hp
  rw [hp]
  field_simp
  ring

theorem errorBound (z c d a b da db ε : ℝ) (hd : d ≠ 0)
    (he : b - c*a = d*z) (ha : |da-a| ≤ ε) (hb : |db-b| ≤ ε) :
    |(db-c*da)/d-z| ≤ (1+|c|)*ε/|d| := by
  have eqn : (db-c*da)/d-z = ((db-b) - c*(da-a))/d := by
    rw [div_sub' hd]
    congr 1
    linarith only [he]
  rw [eqn, abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ |db-b| + |c*(da-a)| := abs_sub _ _
    _ ≤ ε + |c| * ε := by rw [abs_mul]; exact add_le_add hb (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    _ = _ := by ring

theorem paddedField (f : ℝ → ℝ) (h u A : ℝ) (hf : HasDerivAt f u h) (hA : A ≠ 0) :
    deriv (fun t => (A*(1+t))*f t) h / A - (1+h)*u = f h := by
  have hc : HasDerivAt (fun t : ℝ => A*(1+t)) A h := by
    simpa using (((hasDerivAt_id h).const_add 1).const_mul A)
  have hp := (hc.mul hf).deriv
  change deriv (fun t => A * (1+t) * f t) h = _ at hp
  rw [hp]
  field_simp
  ring

end IsingGradient
