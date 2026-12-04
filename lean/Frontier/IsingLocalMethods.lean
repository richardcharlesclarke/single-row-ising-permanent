import Frontier.IsingLocalSource
import Mathlib.Analysis.Complex.Basic

/-! Direct column semantics for the normalized v2.0.0 gate stack. The gate
bodies below are read by Lean at elaboration. This module has no dependency
on any earlier Ising trace, extractor or gate specification. -/
namespace Frontier.Ising.Local
open Complex Frontier.Ising.LocalSource
noncomputable section
inductive Raw | idle | h (row : ℕ) (same diff : ℂ) | v (row : ℕ) (same diff : ℂ)
inductive Edge | h (row : ℕ) (diff : ℂ) | v (row : ℕ) (diff : ℂ)
inductive Physical | field | h (row : ℕ) (unequal : ℂ) | v (row : ℕ) (unequal : ℂ)
-- none here means a deliberate single field-only column; some means a
-- unit-agreement bond followed by the cancellation sequence.
abbrev Mark := Option Edge
def reqH (row : ℕ) (same diff : ℂ) := [Raw.h row same diff]
def reqV (row : ℕ) (same diff : ℂ) := [Raw.v row same diff]
def occ (row : ℕ) (zero one : ℂ) : List Raw := gateBody% "def occupation_weights(self, row, zero, one):"
def rowHad : List Raw := gateBody% "def row_two_hadamard(self):"
def rowSpin (zero one : ℂ) : List Raw := gateBody% "def row_two_spin_weights(self, zero, one):"
structure Kind where
  name : String
def Kind.index (kind : Kind) : ℕ := ((kind.name.toList[1]!).toNat - '0'.toNat)
def Kind.isX (kind : Kind) := kind.name.toList.head? == some 'X'
def Kind.isZ2 (kind : Kind) := kind.name == "Z2"
def rotations : List Kind := (rotationTable% : List String).map Kind.mk
def spin (kind : Kind) (scalar coefficient : ℂ) : List Raw := gateBody% "def spin_pauli(self, kind, scalar, coefficient):"
def ports (equal different : ℂ) : List Raw := gateBody% "def ports_parity(self, equal, different):"
def swap (row : ℕ) : List Raw := gateBody% "def fermionic_swap(self, row):"
def logicalHad (row : ℕ) : List Raw := gateBody% "def logical_hadamard(self, row):"
def entry (row : ℕ) (x : ℂ) (onOne := true) : List Raw := gateBody% "def variable(self, row, x, on_one=True):"

def cancelWeights : List ℂ := cancelValues%
def cancel := cancelWeights.map (Physical.h 1)
def initial := Physical.field :: cancel
def physical : Mark → List Physical
  | none => [.field]
  | some (.h r z) => .h r z :: cancel
  | some (.v r z) => .v r z :: cancel

inductive Fault | zeroHorizontal | recursiveZeroVertical deriving DecidableEq
abbrev Result := Except Fault (List Mark)
def horizontal (r : ℕ) (same diff : ℂ) : Result :=
  if same=0 then (if diff=0 then .error .zeroHorizontal else .ok [some (.h r I),some (.h r I)])
  else .ok [some (.h r (diff/same))]
def normalize : Raw → Result
  | .idle => .ok [none]
  | .h r a b => horizontal r a b
  | .v r a b => if a=0 then
      if b=0 then .error .recursiveZeroVertical else
        .ok [some (.h r I),some (.h r I),some (.v r (0/b)),some (.h r I),some (.h r I)]
    else .ok [some (.v r (b/a))]
def joinResult : Result → Result → Result
  | .error e,_ => .error e
  | .ok _,.error e => .error e
  | .ok xs,.ok ys => .ok (xs++ys)
def run : List Raw → Result
  | [] => .ok []
  | r::rs => joinResult (normalize r) (run rs)
def downRange (start stop : ℕ) := (List.range (start-stop)).map (start-·)
def pairRows (p q : ℕ) :=
  let first := 1+2*p
  let second := 1+2*q
  let (a,b) := if first≤second then (first,second) else (second,first)
  downRange (a-1) 0 ++ downRange (b-1) 1
-- None means the source rejects equal logical-bit arguments before emitting.
def pair (p q : ℕ) (a b : ℂ) : Option (List Raw) :=
  if p=q then none else
    let path := pairRows p q
    some (path.flatMap swap ++ ports a b ++ path.reverse.flatMap swap)
def boundary (height : ℕ) : List Raw :=
  (List.range' 1 ((height-1-1+2-1)/2) 2).map (fun r => Raw.v r 2 0)
end
end Frontier.Ising.Local
