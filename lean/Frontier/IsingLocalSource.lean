import Lean

/-! A release-specific reader. It reads Python method bodies themselves; no
column trace or result of executing Python is an input. Class and signature
are part of the lookup. Blank and full/inline comments have no gate effect.
The release uses no '#' inside a string in these methods. -/
namespace Frontier.Ising.LocalSource
-- Include the v2.0.0 compiler sources shipped in this repository.
def gridFile := include_str "../../ising-second-row/verification/compile_grid.py"
def normFile := include_str "../../ising-second-row/verification/normalized.py"
abbrev Lines := List (Nat × String)
private def trimmed (s : String) := s.trimAscii.toString
private def meaningful (source : String) : Lines := (source.splitOn "\n").filterMap fun raw =>
  let s := ((raw.splitOn "#").head!).trimAsciiEnd.toString
  if s.isEmpty then none else some (s.length - s.trimAsciiStart.toString.length, trimmed s)

private def sectionAfter (ls : Lines) (indent : Nat) (head : String) : Except String Lines := do
  let hits := ls.filter (· == (indent,head))
  if hits.length != 1 then throw s!"expected one definition of {head}"
  return ((ls.dropWhile (· != (indent,head))).drop 1).takeWhile (·.1 > indent)

def method (signature : String) : Except String Lines := do
  let norm ← sectionAfter (meaningful normFile) 0 "class NormalizedGrid(Grid):"
  let grid ← sectionAfter (meaningful gridFile) 0 "class Grid:"
  let name := (signature.splitOn "(").head! ++ "("
  let chosen := if norm.any (fun p => p.1 == 4 && p.2.startsWith name) then norm else grid
  sectionAfter chosen 4 signature

-- Parenthesized Python continuations in the fixed source. No other newline
-- is joined. Indentation is retained on every logical statement.
def logical : Lines → Lines
  | (i,"self.bare(vertical={int(kind[1]) - 1: (scalar + coefficient,") ::
    (53,"scalar - coefficient)})") :: rest =>
    (i,"self.bare(vertical={int(kind[1]) - 1: (scalar + coefficient, scalar - coefficient)})") :: logical rest
  | x::xs => x::logical xs
  | [] => []

-- A call's commas only delimit arguments at depth zero.
def arguments (s : String) : Except String (List String) := do
  let mut depth : Int := 0
  let mut acc := ""
  let mut out := []
  for c in s.toList do
    if c == ',' && depth == 0 then
      out := out ++ [trimmed acc]; acc := ""
    else
      if "({[".toList.contains c then depth := depth+1
      if ")}]".toList.contains c then depth := depth-1
      if depth < 0 then throw "unbalanced argument"
      acc := acc.push c
  if depth != 0 then throw "unbalanced argument"
  return if acc.isEmpty then out else out ++ [trimmed acc]

def inside (s left right : String) : Option String :=
  if s.startsWith left && s.endsWith right then some ((s.drop left.length).dropEnd right.length).toString else none

-- A small precedence-aware scalar grammar. The output is fully parenthesized.
-- Binary operators in the Python source use spaces. Unrecognized leaves fail.
partial def expr (s : String) : Except String String := do
  let s := trimmed s
  let cs := s.toList
  for ops in [["+", "-"],["*", "/"]] do
    let mut depth : Int := 0
    let mut atOp : Option Nat := none
    for (c,i) in cs.zipIdx do
      if c == '(' then depth := depth+1
      if c == ')' then depth := depth-1
      if depth==0 && ops.contains (String.singleton c) && i>0 && cs[i-1]? == some ' ' then atOp := some i
    if let some i := atOp then
      return "(" ++ (←expr (String.ofList (cs.take i))) ++ " " ++ String.singleton cs[i]! ++ " " ++
        (←expr (String.ofList (cs.drop (i+1)))) ++ ")"
  if let some x := inside s "sp.Rational(" ")" then
    let [a,b] ← arguments x | throw "Rational arity"
    return "(" ++ (←expr a) ++ " / " ++ (←expr b) ++ ")"
  if let some x := inside s "(" ")" then return ←expr x
  if s.startsWith "-" then return "(-" ++ (←expr (s.drop 1).toString) ++ ")"
  if s=="HALF" then return "(1/2)"
  if s=="int(kind[1])" then return "kind.index"
  if s.toNat?.isSome || ["row","k","x","zero","one","equal","different","I","scalar","coefficient","kind"].contains s then return s
  throw s!"unsupported gate expression {s}"

private def call (line : String) : Except String String := do
  if line=="self.columns.append(Column())" then return "[Raw.idle]"
  if line=="self.scale *= 2" then return "[]"
  for (head,fn) in [("self.bare({","reqH"),("self.bare(vertical={","reqV")] do
    if let some body := inside line head "})" then
      let [row,values] := body.splitOn ": " | throw "expected one bond"
      let some tup := inside values "(" ")" | throw "expected weight pair"
      let [a,b] ← arguments tup | throw "bond arity"
      return "(" ++ String.intercalate " " [fn,←expr row,←expr a,←expr b] ++ ")"
  for (name,fn,n) in [("occupation_weights","occ",3),("row_two_hadamard","rowHad",0),
        ("row_two_spin_weights","rowSpin",2),("spin_pauli","spin",3),("logical_hadamard","logicalHad",1)] do
    if let some body := inside line ("self."++name++"(") ")" then
      let args ← arguments body
      unless args.length == n do throw s!"wrong arity for {name}"
      return "(" ++ String.intercalate " " (fn :: (←args.mapM expr)) ++ ")"
  throw s!"unsupported gate statement {line}"

-- Each closed suite consumes exactly its own indented body. Alternatives
-- are interpreted together; reordering gate calls reorders the output list.
partial def suite (d : Nat) (xs : Lines) : Except String String := do
  let (i,line)::rest := xs | return "[]"
  if i != d then throw s!"unexpected indentation {line}"
  let body := rest.takeWhile (·.1 > d)
  let tail := rest.drop body.length
  let mut next := tail
  let chunk ← (do
    if line == "if kind.startswith(\"X\"):" then
      let (j,"elif kind == \"Z2\":")::ys := tail | throw "missing elif"
      let mid := ys.takeWhile (·.1>d)
      let (l,"else:")::zs := ys.drop mid.length | throw "missing else"
      if j != d || l != d then throw "misplaced alternative"
      let last := zs.takeWhile (·.1>d)
      return "(if kind.isX then "++(←suite (d+4) body)++" else if kind.isZ2 then "++
        (←suite (d+4) mid)++" else "++(←suite (d+4) last)++")"
    if line=="if not on_one:" then
      return "(if !onOne then "++(←suite (d+4) body)++" else [])"
    if line=="for k in (row, row + 1):" then
      return "([row,row+1].flatMap (fun k => "++(←suite (d+4) body)++"))"
    if line=="for kind in reversed(ROTATIONS):" || line=="for kind in ROTATIONS:" then
      let kinds := if line.contains "reversed" then "rotations.reverse" else "rotations"
      return "("++kinds++".flatMap (fun kind => "++(←suite (d+4) body)++"))"
    if let some items := inside line "for zero, one in (" "):" then
      let vals ← (←arguments items).mapM fun pair => do
        let some tup := inside pair "(" ")" | throw "expected tuple"
        let [a,b] ← arguments tup | throw "expected weight pair"
        return "("++(←expr a)++","++(←expr b)++")"
      return "((["++String.intercalate "," vals++"] : List (ℂ × ℂ)).flatMap (fun (zero,one) => "++
        (←suite (d+4) body)++"))"
    unless body.isEmpty do throw "unexpected nested statements"
    call line : Except String String)
  if line=="if kind.startswith(\"X\"):" then
    let ys := tail.drop 1
    let zs := (ys.dropWhile (·.1>d)).drop 1
    next := zs.dropWhile (·.1>d)
  return "("++chunk++" ++ "++(←suite d next)++")"

open Lean Elab Term in
elab "gateBody%" signature:str : term => do
  let .ok rows := method signature.getString | throwError "method lookup failed"
  let .ok generated := suite 8 (logical rows) | throwError "unsupported method body: {repr (suite 8 (logical rows))}"
  let .ok stx := Parser.runParserCategory (←getEnv) `term generated | throwError "invalid gate term: {generated}"
  elabTerm stx none

-- Source-guarded primitive models: every statement and indentation level
-- must match, including exception paths and scale-only writes.
def requireBody (signature : String) (lines : List String) : Except String Unit := do
  let expected := lines.map fun s => (8+s.length-s.trimAsciiStart.toString.length, trimmed s)
  unless (←method signature) == expected do throw s!"primitive body mismatch: {signature}"
end Frontier.Ising.LocalSource

namespace Frontier.Ising.LocalSource
private def rotationNames : Except String (List String) := do
  let [(_,first)] := (meaningful gridFile).filter (fun p => p.1==0 && p.2.startsWith "ROTATIONS = (")
    | throw "missing rotation table"
  let continuation := ((meaningful gridFile).dropWhile (·.2 != first)).drop 1
  let [( _,second)] := continuation.takeWhile (·.1>0) | throw "unexpected rotation layout"
  let some values := inside (first++second) "ROTATIONS = (" ")" | throw "bad rotation tuple"
  (←arguments values).mapM fun s => do
    let some v := inside s "\"" "\"" | throw "nonliteral rotation"
    unless ["X1","X2","X3","Z1Z2","Z2Z3","Z2"].contains v do throw "unknown rotation"
    return v
open Lean Elab Term in
elab "rotationTable%" : term => do
  let .ok v := rotationNames | throwError "invalid rotation declaration"
  return toExpr v

def cancelSource : Except String String := do
  let [(8,assign),(8,loop),(12,emit),(8,scale)] ← method "def cancel_field(self):" | throw "bad cancellation body"
  unless loop=="for value in (*q, 0, *q):" && emit=="self.columns.append(Column({1: (1, value)}))"
      && scale=="self.scale *= sp.Rational(448, 9)" do throw "bad cancellation statements"
  let some items := inside assign "q = (" ")" | throw "expected cancellation weights"
  let values ← (←arguments items).mapM expr
  return "(let q : List ℂ := ["++String.intercalate "," values++"]; q ++ [0] ++ q)"
open Lean Elab Term in
elab "cancelValues%" : term => do
  let .ok v := cancelSource | throwError "bad field cancellation"
  let .ok stx := Parser.runParserCategory (←getEnv) `term v | throwError "in cancellation"
  elabTerm stx none
end Frontier.Ising.LocalSource

namespace Frontier.Ising.LocalSource
-- These four structural primitives manipulate dictionaries/columns directly.
-- Match their complete bodies before using the corresponding column semantics.
def primitiveContracts : Except String Unit := do
  requireBody "def __init__(self, logical_bits):" [
    "self.height = 1 + 2 * logical_bits","self.columns = [Column()]",
    "self.scale = 2 ** self.height","self.cancel_field()"]
  requireBody "def normalized_bond(self, row, ratio, horizontal):" [
    "bond = {row: (1, ratio)}",
    "self.columns.append(Column(bond) if horizontal else Column(vertical=bond))",
    "self.cancel_field()"]
  requireBody "def bare(self, horizontal=None, vertical=None):" [
    "for row, (same, diff) in (horizontal or {}).items():",
    "    if same == 0:", "        if diff == 0:", "            raise ValueError(\"Zero matrix\")",
    "        self.normalized_bond(row, I, True)", "        self.normalized_bond(row, I, True)",
    "        self.scale *= 2 * I / diff", "    else:",
    "        self.normalized_bond(row, sp.cancel(diff / sp.sympify(same)), True)",
    "        self.scale /= sp.sympify(same)",
    "for row, (same, diff) in (vertical or {}).items():", "    if same == 0:",
    "        self.bare({row: (0, 1)})","        self.bare(vertical={row: (diff, 0)})",
    "        self.bare({row: (0, 1)})","    else:",
    "        self.normalized_bond(row, sp.cancel(diff / sp.sympify(same)), False)",
    "        self.scale /= sp.sympify(same)"]
  requireBody "def prepare_or_close(self):" [
    "self.bare(vertical={j: (2, 0) for j in range(1, self.height - 1, 2)})"]
  requireBody "def pair_parity(self, first_bit, second_bit, equal, different):" [
    "a, b = sorted((1 + 2 * first_bit, 1 + 2 * second_bit))",
    "if a == b:", "    raise ValueError(\"Distinct logical bits required\")",
    "swaps = list(chain(range(a - 1, 0, -1), range(b - 1, 1, -1)))",
    "for row in swaps:", "    self.fermionic_swap(row)",
    "self.ports_parity(equal, different)", "for row in reversed(swaps):","    self.fermionic_swap(row)"]
  let grid := meaningful gridFile
  for line in ["I = sp.I","HALF = sp.Rational(1, 2)"] do
    if (grid.filter (· == (0,line))).length != 1 then throw s!"constant binding {line}"
  let col ← sectionAfter grid 0 "class Column:"
  if col != [(4,"horizontal: dict = field(default_factory=dict)"),(4,"vertical: dict = field(default_factory=dict)")] then
    throw "column layout changed"
  unless (meaningful normFile).contains (0,"from compile_grid import Grid, Column, I") do throw "unexpected imports"
open Lean Elab Command in
run_cmd do
  let .ok () := primitiveContracts | throwError "local primitive definitions did not match: {repr primitiveContracts}"
end Frontier.Ising.LocalSource
