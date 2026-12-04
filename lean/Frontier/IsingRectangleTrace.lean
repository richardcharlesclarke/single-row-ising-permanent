import Frontier.IsingWholeRectangle
namespace Frontier.Ising.Rectangle.Trace
open Complex Frontier.Ising.Port Frontier.Ising.Assembly
inductive Weight (n : ℕ)
  | fixed (a b : ℤ) (d : ℕ)
  | entry (i j : Fin n)
  | phase (k : Fin n.size)
  | minusPhase (k : Fin n.size)
  | offset (k : Fin n.size)
inductive Token (n : ℕ)
  | field
  | initial
  | h (r : ℕ) (w : Weight n)
  | v (r : ℕ) (w : Weight n)
noncomputable def valW {n} (A : Matrix (Fin n) (Fin n) ℂ) : Weight n → ℂ
  | .fixed a b d => coeff a b d
  | .entry i j => A i j
  | .phase k => ratio (digitPhase n k)
  | .minusPhase k => -(ratio (digitPhase n k))
  | .offset k => ratio (special n k)
noncomputable def decode {n} (A : Matrix (Fin n) (Fin n) ℂ) : Token n → List C
  | .field => [.idle]
  | .initial => packet .idle
  | .h r w => packet (.H r (valW A w))
  | .v r w => packet (.V r (valW A w))

private def fixedT {n} : Fixed → Token n
  | .field => .field
  | .h r a b d => .h (match r with | .top => 0 | .mid => 1 | .bot => 2) (.fixed a b d)
  | .v r a b d => .v (match r with | .upper => 0 | .lower => 1) (.fixed a b d)
private abbrev posI {n} : Weight n := .fixed 0 1 1
private abbrev negI {n} : Weight n := .fixed 0 (-1) 1
def swap {n} (r : ℕ) : List (Token n) :=
  [.h r posI,.h (r+1) posI,.v r negI,.h r negI,.h (r+1) negI,.v r negI,.h r posI,.h (r+1) posI]
def variableT {n} (i j : Fin n) : List (Token n) :=
  let r := lead (address i j)
  [.h r posI,.v r negI,.h r posI,.v r (.entry i j),.h r posI,.v r negI,.h r posI]
def endpoint {n} (p : Fin (count n)) : Token n := .v (lead p.val) (.fixed 0 0 1)
def off {n} (q : ℕ) (k : Fin n.size) : List (Token n) :=
  if k.val+1=n.size then [.h (lead q) posI,.h (lead q) posI] else [.h (lead q) (.offset k)]
def interact {n} (p q : ℕ) (k : Fin n.size) : List (Token n) :=
  [.h (lead p) (.phase k),.h (lead q) (.phase k)] ++ (route p q).flatMap swap ++
    (before.map fixedT ++ [.h 1 (.minusPhase k)] ++ after.map fixedT) ++
    (route p q).reverse.flatMap swap
def each {n α} (f : Fin n → List α) := (List.ofFn f).flatten
def lineT (n : ℕ) (l : Fin (2*n)) (es : Fin n → Fin n × Fin n) :=
  each fun k : Fin n.size =>
    let q := aux n n.size l.val k.val
    off q k ++ each fun i : Fin n => interact (address (es i).1 (es i).2) q k
def transcription (n : ℕ) : List (Token n) :=
  let ends := List.ofFn (@endpoint n)
  [.initial] ++ ends ++
    (each (fun i => each fun j => variableT (n:=n) i j) ++
     each (fun i : Fin n => lineT n (rowId i) (fun j => (i,j))) ++
     each (fun j : Fin n => lineT n (colId j) (fun i => (i,j)))) ++ ends

private theorem fixedDecode {n} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fixed) :
    decode A (fixedT x) = (expand x).map portLift := by
  cases x with
  | field => rfl
  | h r a b d => cases r <;> rfl
  | v r a b d => cases r <;> rfl
private theorem decodeBefore {n} (A : Matrix (Fin n) (Fin n) ℂ) (xs : List Fixed) :
    (xs.map fixedT).flatMap (decode A) = (xs.flatMap expand).map portLift := by
  induction xs <;> simp_all [fixedDecode]
private theorem swapDecode {n} (A : Matrix (Fin n) (Fin n) ℂ) (r : ℕ) :
    (swap r).flatMap (decode A) = twoCols r swapEdges := by
  simp [swap,swapEdges,twoCols,lifted,decode,posI,negI,valW,coeff]
private theorem variableDecode {n} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (variableT i j).flatMap (decode A) = (entry (address i j) (A i j)).cols := by
  simp [variableT,entry,twoCols,varEdges,lifted,decode,posI,negI,valW,coeff]
private theorem offDecode {n} (A : Matrix (Fin n) (Fin n) ℂ) (q : ℕ) (k : Fin n.size) :
    (off q k).flatMap (decode A) = (Rectangle.offset n q k).cols := by
  change _ = twoCols (lead q) (offsetEdges (special n k))
  unfold off offsetEdges
  by_cases h : k.val+1=n.size
  · simp only [h,(specialIff n k).mpr h,ite_true]; simp [twoCols,decode,valW,posI,lifted,coeff]
  · simp only [h,mt (specialIff n k).mp h,ite_false]; simp [twoCols,decode,valW,lifted,ratio]
private theorem intDecode {n} (A : Matrix (Fin n) (Fin n) ℂ) (p q : ℕ) (k : Fin n.size) :
    (interact p q k).flatMap (decode A) = (interaction n p q k).cols := by
  have paths (xs : List ℕ) : (xs.flatMap swap).flatMap (decode A) = swapPath xs := by
    induction xs <;> simp_all [swapPath,swapDecode]
  unfold interact interaction routedCols core normalized
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,paths,decodeBefore,
    List.map_append,decode,valW]
  simp [packet,cancelCols,portLift,List.append_assoc]

private theorem eachDecode {n m} (A : Matrix (Fin n) (Fin n) ℂ) (ts : Fin m → List (Token n))
    (gs : Fin m → Segment) (h : ∀ i, (ts i).flatMap (decode A) = (gs i).cols) :
    (each ts).flatMap (decode A) = (batch gs).cols := by
  have dist (ss : List (List (Token n))) :
      ss.flatten.flatMap (decode A) = ss.flatMap (fun ts => ts.flatMap (decode A)) := by
    induction ss <;> simp_all
  simp only [each,dist,batch,group,List.flatMap_def,List.map_ofFn,Function.comp_def] at *
  simp only [h]
private theorem lineDecode {n} (A : Matrix (Fin n) (Fin n) ℂ) (l : Fin (2*n)) (es : Fin n → Fin n × Fin n) :
    (lineT n l es).flatMap (decode A) = (line n l es).cols := by
  apply eachDecode; intro k
  simp only [List.flatMap_append,offDecode,group,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  congr 1; apply eachDecode; intro i; exact intDecode .. 

theorem transcriptionExact {n} (A : Matrix (Fin n) (Fin n) ℂ) :
    (transcription n).flatMap (decode A) = emitted A := by
  have ends : (List.ofFn (@endpoint n)).flatMap (decode A) = endCols (count n) := by
    simp [endCols,pairs,List.flatMap_def,List.map_ofFn,Function.comp_def,endpoint,decode,valW,coeff]
  have vars : (each (fun i => each fun j => variableT (n:=n) i j)).flatMap (decode A) =
      (batch fun i => batch fun j => entry (address i j) (A i j)).cols := by
    apply eachDecode; intro i; apply eachDecode; intro j; exact variableDecode ..
  have lines (f : Fin n → Fin (2*n)) (es : Fin n → Fin n → Fin n × Fin n) :
      (each fun i => lineT n (f i) (es i)).flatMap (decode A) =
      (batch fun i => line n (f i) (es i)).cols := eachDecode _ _ _ (fun _ => lineDecode ..)
  simp only [transcription,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    ends,vars,lines,decode,emitted,middle,group,List.append_assoc]
#print axioms transcriptionExact
end Frontier.Ising.Rectangle.Trace
