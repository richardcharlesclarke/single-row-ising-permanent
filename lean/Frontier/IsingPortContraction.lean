import Frontier.IsingPortBondsData

namespace Frontier.Ising.Port
open Complex
noncomputable section
-- Integer real and imaginary parts, with the common denominator tracked once
-- for each fixed physical edge. No rounding or floating-point arithmetic.
abbrev G := ℤ × ℤ
def addG (u v : G) : G := (u.1+v.1,u.2+v.2)
def mulG (u v : G) : G := (u.1*v.1-u.2*v.2,u.1*v.2+u.2*v.1)
def embed (u : G) : ℂ := (u.1:ℂ) + (u.2:ℂ)*I
@[simp] theorem ePair (a b : ℤ) : embed (a,b) = (a:ℂ)+(b:ℂ)*I := rfl
@[simp] theorem eAdd (u v : G) : embed (addG u v) = embed u + embed v := by
  simp [embed,addG]; ring
@[simp] theorem eMul (u v : G) : embed (mulG u v) = embed u * embed v := by
  apply Complex.ext <;> simp [embed,mulG,Complex.mul_re,Complex.mul_im]

structure Eight where
  a0 : G
  a1 : G
  a2 : G
  a3 : G
  a4 : G
  a5 : G
  a6 : G
  a7 : G
deriving DecidableEq
def atSpin (v : Eight) : Spin → G
  | (false,false,false) => v.a0
  | (false,false,true) => v.a1
  | (false,true,false) => v.a2
  | (false,true,true) => v.a3
  | (true,false,false) => v.a4
  | (true,false,true) => v.a5
  | (true,true,false) => v.a6
  | (true,true,true) => v.a7
def tab (f : Spin → G) : Eight :=
  ⟨f (false,false,false),f (false,false,true),f (false,true,false),f (false,true,true),
   f (true,false,false),f (true,false,true),f (true,true,false),f (true,true,true)⟩
@[simp] theorem atTab (f : Spin → G) (s : Spin) : atSpin (tab f) s = f s := by
  obtain ⟨a,b,c⟩ := s; cases a <;> cases b <;> cases c <;> rfl
def wave (v : Eight) : Wave := fun s => embed (atSpin v s)

def intStep (f : Fixed) (v : Eight) : Eight := tab fun s =>
  match f with
  | .field => mulG (if s.2.1 then (2,0) else (1,0)) (atSpin v s)
  | .h r a b d => addG (mulG ((d:ℤ),0) (atSpin v s)) (mulG (a,b) (atSpin v (flip r s)))
  | .v r a b d => mulG (if different r s then (a,b) else ((d:ℤ),0)) (atSpin v s)
def divisor : Fixed → ℕ
  | .field => 1
  | .h _ _ _ d | .v _ _ _ d => d
def scale : Fixed → ℂ
  | .field => 1
  | .h _ _ _ d | .v _ _ _ d => κ/d

theorem stepSound (f : Fixed) (hd : divisor f ≠ 0) (v : Eight) (c : ℂ) :
    raw (expand f) (fun s => c*wave v s) = fun s => (c*scale f)*wave (intStep f v) s := by
  cases f with
  | field =>
    funext s; cases h : s.2.1 <;> simp [expand,raw,column,bare,intStep,wave,h,scale]
    ring
  | h r a b d =>
    rw [expand,cancelExact]; funext s
    have dn : (d:ℂ)≠0 := by exact_mod_cast hd
    simp [edgeOf,bare,wave,intStep,scale,coeff]
    field_simp
  | v r a b d =>
    rw [expand,cancelExact]; funext s
    have dn : (d:ℂ)≠0 := by exact_mod_cast hd
    cases h : different r s <;> simp [edgeOf,bare,wave,intStep,scale,coeff,h] <;>
      field_simp

def intRun (fs : List Fixed) (v : Eight) := fs.foldl (fun u f => intStep f u) v
def listScale (fs : List Fixed) := (fs.map scale).prod
theorem runSound (fs : List Fixed) (hd : ∀ f ∈ fs, divisor f ≠ 0) (v : Eight) (c : ℂ) :
    raw (fs.flatMap expand) (fun s => c*wave v s) =
      fun s => (c*listScale fs)*wave (intRun fs v) s := by
  induction fs generalizing v c with
  | nil => simp [raw,intRun,listScale]
  | cons f fs ih =>
    simp only [List.flatMap_cons,raw,List.foldl_append]
    change raw (fs.flatMap expand) (raw (expand f) _) = _
    rw [stepSound _ (hd f (by simp)) v c, ih (fun g hg => hd g (by simp [hg]))]
    simp [intRun,listScale,mul_assoc]

def walsh (k : Spin) : Eight := tab fun s =>
  (if parity (k.1 && s.1,k.2.1 && s.2.1,k.2.2 && s.2.2) then -1 else 1,0)
def midFlip (v : Eight) := tab fun s => atSpin v (flip .mid s)
def times (i : ℤ) (v : Eight) := tab fun s => mulG (i,0) (atSpin v s)

end
end Frontier.Ising.Port
