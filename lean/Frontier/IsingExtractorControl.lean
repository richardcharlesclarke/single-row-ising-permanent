import Frontier.IsingReleaseRectangle

/-! An imperative, early-exit semantics. Locals assigned in a loop survive
into its next iteration and its continuation. Out is an ordered column log.
The proof rules allow arbitrary invocations, including correlated outputs. -/
namespace Frontier.Ising.Extractor
inductive Status | next | returned | raised deriving DecidableEq, Repr
structure Run (σ out : Type) where
  status : Status
  locals : σ
  log : List out

def thenRun (r : Run σ out) (next : σ → Run σ out) : Run σ out :=
  match r.status with
  | .next => let u := next r.locals; ⟨u.status,u.locals,r.log ++ u.log⟩
  | _ => r

abbrev Action (σ out : Type) := σ → Run σ out
def nop : Action σ out := fun s => ⟨.next,s,[]⟩
def put (f : σ → σ) : Action σ out := fun s => ⟨.next,f s,[]⟩
def emit (f : σ → List out) : Action σ out := fun s => ⟨.next,s,f s⟩
def stop (t : Status) : Action σ out := fun s => ⟨t,s,[]⟩
def seq (a b : Action σ out) : Action σ out := fun s => thenRun (a s) b
def iterations (body : α → Action σ out) : List α → Action σ out
  | [] => nop
  | x::xs => seq (body x) (iterations body xs)

-- A rule about the actual execution, including its exit status and final
-- locals. Each iteration must reestablish the invariant for the next.
def Ensures (a : Action σ out) (P Q : σ → Prop) (trace : List out)
    (exit : Status := .next) := ∀ s, P s → ∃ t, a s = ⟨exit,t,trace⟩ ∧ Q t

theorem sequence (a b : Action σ out) {P Q R : σ → Prop} {x y : List out} {k}
    (ha : Ensures a P Q x) (hb : Ensures b Q R y k) :
    Ensures (seq a b) P R (x++y) k := by
  intro s hs
  obtain ⟨t,ht,hq⟩ := ha s hs
  obtain ⟨u,hu,hr⟩ := hb t hq
  exact ⟨u,by simp [seq,ht,thenRun,hu],hr⟩

theorem loopRule {P : σ → Prop} {xs : List α} {body : α → Action σ out}
    {f : α → List out} (h : ∀ x ∈ xs, Ensures (body x) P P (f x)) :
    Ensures (iterations body xs) P P (xs.flatMap f) := by
  induction xs with
  | nil => exact fun s hs => ⟨s,rfl,hs⟩
  | cons x xs ih =>
    apply sequence
    · exact h x (by simp)
    · exact ih (fun i hi => h i (by simp [hi]))

theorem returnedSkips (s : σ) (rest : Action σ out) :
    seq (stop .returned) rest s = ⟨.returned,s,[]⟩ := rfl
end Frontier.Ising.Extractor
