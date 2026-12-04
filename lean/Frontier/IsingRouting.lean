import Std

/-! Verify the sign and direction of each Pauli conjugation by applying both
sides to every three-spin basis vector. Exact Gaussian integers are coordinates
of amplitudes in the basis 1,i. Rotation normalization cancels in U A = B U. -/
namespace Frontier.Ising.Routing

abbrev Spin := Bool × Bool × Bool
private instance (P : Spin → Prop) [DecidablePred P] : Decidable (∀ s, P s) :=
  decidable_of_iff (∀ a b c : Bool, P (a,b,c))
    ⟨fun h ⟨a,b,c⟩ => h a b c, fun h a b c => h (a,b,c)⟩

abbrev G := Int × Int
def gadd (x y : G) : G := (x.1+y.1,x.2+y.2)
def gmul (x y : G) : G := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def unit (k : Nat) : G :=
  match k%4 with | 0 => (1,0) | 1 => (0,1) | 2 => (-1,0) | _ => (0,-1)

inductive P | id | x | y | z deriving DecidableEq
open P
private def wire : P → Bool → Bool × Nat
  | .id,b => (b,0)
  | .x,b => (!b,0)
  | .y,b => (!b,if b then 3 else 1)
  | .z,b => (b,if b then 2 else 0)

structure Gate where
  left : P
  middle : P
  right : P
  minus : Bool := false

private def eval (p : Gate) (s : Spin) : Spin × Nat :=
  let a := wire p.left s.1
  let b := wire p.middle s.2.1
  let c := wire p.right s.2.2
  ((a.1,b.1,c.1),a.2+b.2+c.2+(if p.minus then 2 else 0))

private def amp (basis target : Spin) (phase : Nat) : G :=
  if basis = target then unit phase else (0,0)

private def leftAction (axis input : Gate) (s t : Spin) : G :=
  let p := eval input s
  let q := eval axis p.1
  gadd (amp p.1 t p.2) (amp q.1 t (p.2+q.2+1))

private def rightAction (out axis : Gate) (s t : Spin) : G :=
  let a := eval out s
  let b := eval axis s
  let c := eval out b.1
  gadd (amp a.1 t a.2) (amp c.1 t (b.2+c.2+1))

def correct (axis input out : Gate) := ∀ s t : Spin, leftAction axis input s t = rightAction out axis s t

def chain : Gate → List (Gate × Gate) → Prop
  | _, [] => True
  | a, (p,b) :: steps => correct p a b ∧ chain b steps

-- In order: the manuscript's axis and its claimed signed output.
def steps : List (Gate × Gate) := [
  (⟨id,x,id,false⟩,⟨id,y,id,false⟩), (⟨z,z,id,false⟩,⟨z,x,id,false⟩),
  (⟨x,id,id,false⟩,⟨y,x,id,false⟩), (⟨id,z,z,false⟩,⟨y,y,z,true⟩),
  (⟨id,x,id,false⟩,⟨y,z,z,false⟩), (⟨id,id,x,false⟩,⟨y,z,y,false⟩),
  (⟨z,z,id,false⟩,⟨x,id,y,false⟩), (⟨id,z,z,false⟩,⟨x,z,x,false⟩),
  (⟨id,x,id,false⟩,⟨x,y,x,false⟩), (⟨id,z,id,false⟩,⟨x,x,x,false⟩)]

theorem tenRotations : chain ⟨id,z,id,false⟩ steps := by
  simp only [steps,chain,correct]; decide

-- Flipping the fourth sign alone breaks the claimed intertwining equation.
theorem fourthSignMatters : ¬ correct ⟨id,z,z,false⟩ ⟨y,x,id,false⟩ ⟨y,y,z,false⟩ := by
  unfold correct; decide

#print axioms tenRotations
#print axioms fourthSignMatters
end Frontier.Ising.Routing
