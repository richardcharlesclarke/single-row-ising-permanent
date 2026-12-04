import Frontier.IsingRectangleTrace
namespace Frontier.Ising.Release
open Complex Frontier.Ising.Port
-- Certificates record the raw additions, products, divisions and branch tests
-- executed in the archived methods. Closed Gaussian rational expressions can
-- be checked by separating their real and imaginary parts.
macro "release_arithmetic" : tactic => `(tactic|
  first
  | solve | norm_num [coeff,ratio,Complex.I_sq]
  | solve | apply Complex.ext <;> norm_num [coeff,Complex.div_re,Complex.div_im,
      Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im]
  | solve | norm_num [coeff,ratio] <;> field_simp <;> ring
  | solve | apply mul_ne_zero <;> first | assumption | norm_num
  | solve | intro h; apply_assumption <;> linear_combination (norm := (field_simp; ring)) 4*h
  | solve | intro h; apply_fun Complex.re at h <;> norm_num [Complex.div_re,Complex.div_im,
      Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im] at h
  | solve | intro h; apply_fun Complex.im at h <;> norm_num [Complex.div_re,Complex.div_im,
      Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im] at h)
end Frontier.Ising.Release
