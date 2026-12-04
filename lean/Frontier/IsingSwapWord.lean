import Frontier.IsingRailAssembly

namespace Frontier.Ising.Assembly
open Complex
private abbrev Amplitude := Bool → Bool → ℂ

private def both (z : ℂ) (v : Amplitude) (a b : Bool) :=
  (if a then z else 1) * (if b then z else 1) * v a b

private def mix (p q : ℂ) (v : Amplitude) (a b : Bool) :=
  p * v a b + q * v (!a) (!b)

-- Grid.fermionic_swap in occupation coordinates, read from the input outward.
noncomputable def swapWord (v : Bool → Bool → ℂ) : Bool → Bool → ℂ :=
  both (-I) (mix (1/2) (I/2) (both I (mix 1 I (both (-I) v))))

theorem swapWordExact (v : Bool → Bool → ℂ) (a b : Bool) :
    swapWord v a b = if a && b then -v b a else v b a := by
  cases a <;> cases b <;> apply Complex.ext <;>
    simp [swapWord,both,mix,Complex.mul_re,Complex.mul_im,div_ofNat_re,div_ofNat_im] <;> ring

#print axioms swapWordExact
end Frontier.Ising.Assembly
