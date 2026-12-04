import Frontier.IsingExtractorControl
namespace Frontier.Ising.Extractor
open Complex Frontier.Ising.Port Frontier.Ising.Release Frontier.Ising.Rectangle
noncomputable section

-- The horizontal branch of NormalizedGrid.bare consumes agreement and
-- disagreement weights. Both zero raises; zero agreement alone emits twice.
def horizontal (r : ℕ) (same diff : ℂ) : Option (List C) :=
  if same=0 then (if diff=0 then none else
    some (packet (.H r I) ++ packet (.H r I)))
  else some (packet (.H r (diff/same)))

def pyOccupation (r : ℕ) (w : ℂ) :=
  horizontal r ((1+w)*(1/2)) ((1-w)*(1/2))

theorem occupationAgrees (r : ℕ) (w : ℂ) :
    pyOccupation r w = some (occupation r 1 w) := by
  by_cases special : w = -1
  · subst w; norm_num [pyOccupation,horizontal,occupation,exceptional,bondEq,coeff]
  · have nz : 1+w≠0 := by intro h; apply special; linear_combination h
    have hn : (1+w)*(1/2:ℂ)≠0 := mul_ne_zero nz (by norm_num)
    simp only [pyOccupation,horizontal,ite_eq_right hn,occupation,ite_true,
      ite_eq_right special,ordinary,bondEq]
    congr 3
    unfold ratio
    field_simp

-- Python range(start, stop, -1) emits start, start-1, ... while above stop.
def backwards (start stop : ℕ) := (List.range (start-stop)).map (start-·)
theorem backwardsEq (a b : ℕ) : backwards a b = descending a b := by
  apply List.ext_getElem
  · simp [backwards,descending]
  · intro i h _
    have hi : i < a-b := by simpa [backwards] using h
    simp [backwards,descending]
    omega

def pyPair (p q : ℕ) (z : ℂ) : Option (List C) :=
  let x := 1+2*p
  let y := 1+2*q
  let (a,b) := if x≤y then (x,y) else (y,x)
  if a=b then none else
    let swaps := backwards (a-1) 0 ++ backwards (b-1) 1
    some (swaps.flatMap swap ++ ports 1 z ++ swaps.reverse.flatMap swap)

theorem pairAgrees {p q : ℕ} (hpq : p<q) (z : ℂ) : pyPair p q z = some (pair p q 1 z) := by
  have lt : 1+2*p<1+2*q := by omega
  simp [pyPair,pair,lt.le,hpq.ne,backwardsEq,List.append_assoc]

theorem sameWire (p : ℕ) (z : ℂ) : pyPair p p z = none ∧ pair p p 1 z = [] := by
  simp [pyPair,pair]

end
end Frontier.Ising.Extractor
