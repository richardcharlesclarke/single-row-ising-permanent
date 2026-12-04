import Frontier.IsingLocalAlgebra
import Frontier.IsingRectangleCounts

/-! Branch tests for the released normalized bond routine. A SymPy expression
and its complex value can disagree about the Python test `same == 0`. -/
namespace Frontier.Ising.Local.Branches
open Complex Frontier.Ising.Local Frontier.Ising.Port Frontier.Ising.Rectangle
noncomputable section

-- A successful call multiplies the existing scale. Each normalized bond
-- contributes κ through cancel_field, in addition to the local rescaling.
def bareScale (horiz : Bool) (a b : ℂ) : Option ℂ :=
  if a = 0 then
    if b = 0 then none
    else some (if horiz then κ^2 * (2*I/b) else κ^5 * (-4/b))
  else some (κ/a)

-- The transfer rules act on a pair of neighboring physical spins.
abbrev Amplitude := Bool → Bool → ℂ
def hor (a b : ℂ) (f : Amplitude) (x y : Bool) := a*f x y + b*f (!x) y
def vert (a b : ℂ) (f : Amplitude) (x y : Bool) := (if x=y then a else b) * f x y

theorem ordinaryH {a : ℂ} (ha : a ≠ 0) (b : ℂ) (f : Amplitude) (x y : Bool) :
    hor 1 (b/a) f x y = (1/a) * hor a b f x y := by
  dsimp [hor]; field_simp

theorem ordinaryV {a : ℂ} (ha : a ≠ 0) (b : ℂ) (f : Amplitude) (x y : Bool) :
    vert 1 (b/a) f x y = (1/a) * vert a b f x y := by
  by_cases h : x=y <;> simp [vert,h] <;> field_simp

theorem flipPair (f : Amplitude) (x y : Bool) :
    hor 1 I (hor 1 I f) x y = 2*I*f (!x) y := by
  simp [hor,mul_add,←mul_assoc]; ring

theorem exceptionalH {b : ℂ} (hb : b ≠ 0) (f : Amplitude) (x y : Bool) :
    hor 1 I (hor 1 I f) x y = (2*I/b) * hor 0 b f x y := by
  rw [flipPair]; simp [hor]; field_simp

theorem exceptionalV {b : ℂ} (hb : b ≠ 0) (f : Amplitude) (x y : Bool) :
    hor 1 I (hor 1 I (vert 1 0 (hor 1 I (hor 1 I f)))) x y =
      (-4/b) * vert 0 b f x y := by
  rw [flipPair]; cases x <;> cases y <;> simp [vert,flipPair,←mul_assoc] <;>
    field_simp <;> ring_nf <;> simp

-- Evaluate a word confined to this row. Reject a wrong row or a field-only
-- marker; every accepted bond represents one complete cancellation packet.
def pairWord (r : ℕ) (f : Amplitude) : List Mark → Option Amplitude
  | [] => some f
  | some (.h j z)::rest => if j=r then pairWord r (hor 1 z f) rest else none
  | some (.v j z)::rest => if j=r then pairWord r (vert 1 z f) rest else none
  | none::_ => none

theorem successfulBond (horiz : Bool) (r : ℕ) (a b : ℂ) (valid : a ≠ 0 ∨ b ≠ 0)
    (f : Amplitude) :
    ∃ marks t out,
      normalize (if horiz then .h r a b else .v r a b) = .ok marks ∧
      bareScale horiz a b = some t ∧ pairWord r f marks = some out ∧
      ∀ x y, κ^marks.length * out x y =
        t * (if horiz then hor a b f else vert a b f) x y := by
  by_cases ha : a=0
  · subst a
    have hb := valid.resolve_left (fun h => h rfl)
    cases horiz <;> simp [normalize,horizontal,bareScale,hb,pairWord,-Bool.forall_bool] <;> intro x y
    · rw [exceptionalV hb]; ring
    · rw [exceptionalH hb]; ring
  · cases horiz <;> simp [normalize,horizontal,bareScale,ha,pairWord,-Bool.forall_bool] <;> intro x y
    · rw [ordinaryV ha]; ring
    · rw [ordinaryH ha]; ring

-- A concrete closed input to CPython's bare() in the companion test.
def disguisedZero : ℂ := ((1 + Real.sqrt 2 : ℝ)^2 - 3 - 2 * Real.sqrt 2 : ℝ)
theorem disguisedValue : disguisedZero = 0 := by
  unfold disguisedZero
  norm_cast
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
theorem disguisedDecision (r : ℕ) :
    normalize (.h r disguisedZero 1) = .ok [some (.h r I), some (.h r I)] ∧
    normalize (.v r disguisedZero 1) =
      .ok [some (.h r I),some (.h r I),some (.v r 0),some (.h r I),some (.h r I)] := by
  simp [disguisedValue, normalize, horizontal]

-- Offset inputs with the same complex value must agree in the old model.
theorem disguisedOffset (r : ℕ) :
    run (occ r 1 (-1+disguisedZero)) = .ok [H r 0 1,H r 0 1] := by
  rw [disguisedValue,add_zero,occExact]
  norm_num [weights]

-- A matrix entry occurs only on the unequal side of (1,x).
theorem entryGuard (r : ℕ) (x : ℂ) :
    normalize (.v r 1 x) = .ok [some (.v r x)] ∧ bareScale false 1 x = some κ := by
  simp [normalize,bareScale]

-- The offset gate is the varying zero guard on the compiler's normal path.
theorem offsetGuard (n : ℕ) (k : Fin n.size) :
    (1 + special n k) * (1/2 : ℂ) = 0 ↔ k.val+1=n.size := by
  rw [←specialIff]
  constructor
  · intro h
    have := (mul_eq_zero.mp h).resolve_right (by norm_num)
    linear_combination this
  · intro h; simp [h]

theorem phaseGuards (n : ℕ) (k : Fin n.size) :
    1+digitPhase n k ≠ 0 ∧ 1+(digitPhase n k)⁻¹ ≠ 0 := by
  obtain ⟨hn,ha⟩ := digitAllowed n k
  refine ⟨ha,fun h => ha ?_⟩
  field_simp [hn] at h
  linear_combination h

#print axioms disguisedDecision
#print axioms successfulBond
#print axioms offsetGuard
end
end Frontier.Ising.Local.Branches
