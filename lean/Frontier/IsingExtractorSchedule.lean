import Frontier.IsingExtractorGates
namespace Frontier.Ising.Extractor
open Frontier.Ising.Release Frontier.Ising.Rectangle Complex

-- One constructor per supported statement spelling. The two-line conditional
-- expression stays one assignment. Indentation comes from the syntax tree.
inductive Op | doc | reject | digits | modulus | root | init | symbols
  | boundary | entry | selectEntries | aux | eta | offset | dataPhase | auxPhase
  | pair | scale | finish deriving DecidableEq
inductive Loop | variables | lines | digits | entries deriving DecidableEq
inductive Script
  | empty
  | cons (op : Op) (rest : Script)
  | guard (body rest : Script)
  | forIn (kind : Loop) (body rest : Script)
  deriving DecidableEq

def spelling : Op → String
  | .doc => "\"\"\"Compile the 2n binary Fourier filters for row and column sums.\"\"\""
  | .reject => "raise ValueError(\"n must be positive\")"
  | .digits => "digits = n.bit_length()"
  | .modulus => "modulus = 2 ** digits"
  | .root => "root = sp.exp(2 * sp.pi * I / (2 * modulus))"
  | .init => "grid = grid_type(n * n + 2 * n * digits)"
  | .symbols => "xs = tuple(sp.symbols(f\"x0:{n*n}\"))"
  | .boundary => "grid.prepare_or_close()"
  | .entry => "grid.variable(1 + 2 * bit, x)"
  | .selectEntries => "entries = (range(index * n, (index + 1) * n) if index < n"
  | .aux => "aux = n * n + index * digits + k"
  | .eta => "eta = root ** (2 ** k)"
  | .offset => "grid.occupation_weights(1 + 2 * aux, 1, eta ** -2)"
  | .dataPhase => "grid.occupation_weights(1 + 2 * bit, 1, eta)"
  | .auxPhase => "grid.occupation_weights(1 + 2 * aux, 1, eta)"
  | .pair => "grid.pair_parity(bit, aux, 1, eta ** -1)"
  | .scale => "grid.scale *= modulus ** (2 * n)"
  | .finish => "return grid, xs"

def loopText : Loop → String
  | .variables => "for bit, x in enumerate(xs):"
  | .lines => "for index in range(2 * n):"
  | .digits => "for k in range(digits):"
  | .entries => "for bit in entries:"

def lineText (d : ℕ) (t : String) := String.ofList (List.replicate (4*d) ' ') ++ t
def statementText (d : ℕ) (op : Op) := [lineText d (spelling op)] ++
  (if op = .selectEntries then [lineText d "           else range(index - n, n*n, n))"] else [])

def render (d : ℕ) : Script → List String
  | .empty => []
  | .cons op rest => statementText d op ++ render d rest
  | .guard body rest => lineText d "if n < 1:" :: (render (d+1) body ++ render d rest)
  | .forIn kind body rest => lineText d (loopText kind) :: (render (d+1) body ++ render d rest)

def steps (ops : List Op) (rest : Script := .empty) := ops.foldr Script.cons rest
def oneEntry := steps [.dataPhase,.auxPhase,.pair]
def oneDigit := steps [.aux,.eta,.offset] (.forIn .entries oneEntry .empty)
def oneLine := steps [.selectEntries] (.forIn .digits oneDigit .empty)
def tailCode := steps [.boundary,.scale,.finish]
def mainCode := steps [.doc] (.guard (steps [.reject])
  (steps [.digits,.modulus,.root,.init,.symbols,.boundary]
    (.forIn .variables (steps [.entry]) (.forIn .lines oneLine tailCode))))

-- Staging only splits on LF. Blanks, indentation and the final empty line
-- stay in the literal; no Python parser or released extractor is invoked.
private def text := include_str "../../ising-second-row/verification/compile_grid.py"
def header := "def permanent_general(n, grid_type=Grid):"
elab "allCompilerLines" : term => return Lean.toExpr (text.splitOn "\n")
elab "prefixWitness" : term => return Lean.toExpr ((text.splitOn "\n").takeWhile (· != header))
def compilerLines : List String := allCompilerLines

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem exactSource : ∃ pre : List String, compilerLines = pre ++ [header] ++ render 1 mainCode ++ [""] := by
  exact ⟨prefixWitness,rfl⟩

structure Frame where
  digits : ℕ := 0
  modulus : ℕ := 0
  root : ℂ := 0
  height : ℕ := 0
  xs : List ℂ := []
  idx : ℕ := 0
  entries : List ℕ := []
  k : ℕ := 0
  aux : ℕ := 0
  eta : ℂ := 0
  bit : ℕ := 0
  x : ℂ := 0

noncomputable section
abbrev Cmd := Action Frame C
def initHeight (n d : ℕ) := 1+2*(n*n+2*n*d)
def selectRange (n idx : ℕ) :=
  if idx<n then List.range' (idx*n) (((idx+1)*n)-(idx*n))
  else List.range' (idx-n) ((n*n-(idx-n)+n-1)/n) n

def invoke (f : Frame → Option (List C)) : Cmd := fun s =>
  match f s with
  | none => ⟨.raised,s,[]⟩
  | some cs => ⟨.next,s,cs⟩

def action (n : ℕ) (val : ℕ → ℂ) : Op → Cmd
  | .doc | .scale => nop
  | .reject => stop .raised
  | .finish => stop .returned
  | .digits => put fun s => {s with digits := n.size}
  | .modulus => put fun s => {s with modulus := 2^s.digits}
  | .root => put fun s => {s with root := Complex.exp (2*Real.pi*I/(2*s.modulus))}
  | .init => fun s => ⟨.next,{s with height := initHeight n s.digits},initial⟩
  | .symbols => put fun s => {s with xs := (List.range (n*n)).map val}
  | .boundary => emit fun s => ends s.height
  | .entry => emit fun s => entryWord (1+2*s.bit) s.x
  | .selectEntries => put fun s => {s with entries := selectRange n s.idx}
  | .aux => put fun s => {s with aux := n*n+s.idx*s.digits+s.k}
  | .eta => put fun s => {s with eta := s.root^(2^s.k : ℕ)}
  | .offset => invoke fun s => pyOccupation (1+2*s.aux) (s.eta^(-2:ℤ))
  | .dataPhase => invoke fun s => pyOccupation (1+2*s.bit) s.eta
  | .auxPhase => invoke fun s => pyOccupation (1+2*s.aux) s.eta
  | .pair => invoke fun s => pyPair s.bit s.aux (s.eta^(-1:ℤ))

-- Materialize the iterable once, then assign the Python loop variable(s)
-- before executing each body with all locals inherited from its predecessor.
def forAction (n : ℕ) (l : Loop) (body : Cmd) : Cmd := fun s =>
  match l with
  | .variables => iterations (fun (p : ℂ × ℕ) t => body {t with bit:=p.2,x:=p.1}) s.xs.zipIdx s
  | .lines => iterations (fun i t => body {t with idx:=i}) (List.range (2*n)) s
  | .digits => iterations (fun k t => body {t with k:=k}) (List.range s.digits) s
  | .entries => iterations (fun p t => body {t with bit:=p}) s.entries s

def execute (n : ℕ) (v : ℕ → ℂ) : Script → Cmd
  | .empty => nop
  | .cons op rest => seq (action n v op) (execute n v rest)
  | .guard body rest => seq (if n<1 then execute n v body else nop) (execute n v rest)
  | .forIn l body rest => seq (forAction n l (execute n v body)) (execute n v rest)
end
end Frontier.Ising.Extractor
