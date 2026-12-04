import Frontier.IsingReleaseLoops
import Frontier.IsingReleaseWords
namespace Frontier.Ising.Release
open Complex Frontier.Ising.Port Frontier.Ising.Assembly Frontier.Ising.Rectangle
noncomputable section

private def entryStep (p q : ℕ) (η : ℂ) :=
  occupation (lead p) 1 η ++ (occupation (lead q) 1 η ++ pair p q 1 (η^(-1:ℤ)))

private def lineWord (n idx : ℕ) :=
  (List.range n.size).flatMap fun k =>
    let q := aux n n.size idx k
    let η := compilerRoot n ^ (2^k : ℕ)
    occupation (lead q) 1 (η^(-2:ℤ)) ++
      (selected n idx).flatMap (fun p => entryStep p q η)

private theorem lineEq {n} (idx : Fin (2*n)) (es : Fin n → Fin n × Fin n)
    (positions : selected n idx.val = List.ofFn (fun i => address (es i).1 (es i).2)) :
    lineWord n idx.val = (line n idx es).cols := by
  unfold lineWord line
  rw [rangeFin,eachCols]
  simp only [positions,List.flatMap_def,List.map_ofFn,Function.comp_def]
  congr 1
  apply congrArg List.ofFn
  funext k
  change occupation _ 1 ((digitPhase n k)^(-2:ℤ)) ++ _ = _
  rw [offsetEq]
  simp only [group,List.flatMap_cons,List.flatMap_nil,List.append_nil,eachCols]
  congr 1
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  have pq := lt_of_lt_of_le (rowMajor (es i).1 (es i).2).2.2 (auxLayout idx.isLt k.isLt).1
  simpa only [entryStep,digitPhase,List.append_assoc] using interactionEq pq k

theorem sourceColumns {n} (_hn : 0<n) (val : ℕ → ℂ) :
    program n val = emitted (fun i j : Fin n => val (address i j)) := by
  let A : Matrix (Fin n) (Fin n) ℂ := fun i j => val (address i j)
  have root : Complex.exp ((2*Real.pi*I)/(2*((2^n.size:ℕ):ℂ)))=compilerRoot n := by
    simp [compilerRoot]
  have en : ends (pyHeight (count n)) = endCols (count n) := by
    have one : endBond = fun r => packet (.V r 0) := by funext r; simp [endBond,bondEq,coeff]
    rw [ends,endsRange,endCols,one]
  have dat : (((List.range (n*n)).map val).zipIdx.flatMap
      (fun ⟨x,p⟩ => entryWord (lead p) x)) =
      (batch (fun i : Fin n => batch fun j : Fin n => entry (address i j) (A i j))).cols := by
    rw [entryIndices]
    simp [List.flatten_flatten,List.flatMap_def,List.map_ofFn,Function.comp_def,eachCols,entryEq,A]
  have lines : (List.range (2*n)).flatMap (lineWord n) =
      (batch (fun i : Fin n => line n (rowId i) (fun j => (i,j)))).cols ++
      (batch (fun j : Fin n => line n (colId j) (fun i => (i,j)))).cols := by
    have row (i : Fin n) := lineEq (rowId i) (fun j => (i,j)) (rowSelected i)
    have col (j : Fin n) := lineEq (colId j) (fun i => (i,j)) (colSelected j)
    rw [splitRanges,List.flatMap_append]
    simp only [List.flatMap_def,List.map_ofFn,Function.comp_def,eachCols]
    dsimp [rowId,colId] at row col
    simp only [row,col,rowId,colId]
  unfold program
  simp only [root]
  change initial ++ (ends (pyHeight (count n)) ++
    ((((List.range (n*n)).map val).zipIdx.flatMap fun ⟨x,p⟩ => entryWord (lead p) x) ++
    ((List.range (2*n)).flatMap (lineWord n) ++ ends (pyHeight (count n))))) = emitted A
  rw [dat,lines,en]
  simp only [initial,bondEq,emitted,middle,group,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc]

theorem sourcePermanent {n} (hn : 0<n) (val : ℕ → ℂ) :
    literal (fieldRow hn) (program n val).tail =
      manuscriptScale n * Matrix.permanent (fun i j : Fin n => val (address i j)) := by
  rw [sourceColumns hn]
  exact spinRectanglePermanent hn _

-- Bind the release's x0, x1, … to arbitrary complex matrix entries.
def flat {n} (A : Matrix (Fin n) (Fin n) ℂ) (p : ℕ) : ℂ :=
  if h : p/n < n ∧ p%n < n then A ⟨p/n,h.1⟩ ⟨p%n,h.2⟩ else 0

theorem flatAddress {n} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    flat A (address i j) = A i j := by
  simp [flat,(rowMajor i j).1,(rowMajor i j).2.1,i.isLt,j.isLt]

theorem releasedRectangle {n} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (programHeight n, program n (flat A)) = (height n, emitted A) := by
  rw [sourceColumns hn]; simp only [flatAddress]; rfl

theorem normalizationGuards (n : ℕ) (k : Fin n.size) :
    digitPhase n k ≠ 0 ∧ 1 + digitPhase n k ≠ 0 ∧
    1 + (digitPhase n k)^(-1:ℤ) ≠ 0 ∧
    (1 + (digitPhase n k)^(-2:ℤ) = 0 ↔ k.val + 1 = n.size) := by
  obtain ⟨nz,h⟩ := digitAllowed n k
  refine ⟨nz,h,?_,?_⟩
  · rw [zpow_neg_one]
    intro e; apply h
    linear_combination (norm := (field_simp [nz]; ring)) digitPhase n k * e
  · rw [←specialIff]; unfold special
    constructor <;> intro e <;> linear_combination e

#print axioms releasedRectangle
#print axioms sourceColumns
#print axioms sourcePermanent
end
end Frontier.Ising.Release
