import Frontier.IsingWholeRectangle
import Frontier.IsingPlacement
namespace Frontier.Ising.Rectangle
open Frontier.Ising.Port Frontier.Ising.Assembly Finset
noncomputable section
private theorem batchLen {n} (f : Fin n → Segment) :
    (batch f).cols.length = ∑ i, (f i).cols.length := by
  simp [batch,group,List.length_flatMap,List.map_ofFn,List.sum_ofFn,Function.comp_def]
private theorem lengthSwapPath (xs : List ℕ) : (swapPath xs).length = 64*xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (twoCols i swapEdges ++ swapPath xs).length = _
    rw [List.length_append,show (twoCols i swapEdges).length=64 from rfl,ih,List.length_cons]; omega

set_option maxRecDepth 10000 in
private theorem lengthPair {n p q} (k : Fin n.size) :
    (interaction n p q k).cols.length = 394+128*(route p q).length := by
  simp only [interaction,routedCols,List.length_append,lengthSwapPath,List.length_reverse]
  change 8+8+64*(route p q).length+378+64*(route p q).length = _
  omega
private theorem lengthOffset {n q} (k : Fin n.size) : (offset n q k).cols.length=8*digitEdges n k := by
  change (twoCols (lead q) (offsetEdges (special n k))).length=_
  unfold offsetEdges digitEdges
  by_cases h : k.val+1=n.size
  · simp only [(specialIff n k).mpr h,h,ite_true]; rfl
  · simp only [mt (specialIff n k).mp h,h,ite_false]; rfl

private theorem lengthLine {n} (hn : 0<n) (l : Fin (2*n)) (es : Fin n → Fin n × Fin n) :
    (line n l es).cols.length = 8*(n.size+1)+394*n*n.size+128*lineSum n l es := by
  simp only [line,batchLen,group,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,
    Nat.add_zero,lengthOffset,lengthPair,sum_add_distrib,←mul_sum,digitCount hn,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,lineSum]
  norm_cast
  ring

theorem emittedWidth {n} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (emitted A).length = gateWidth n n.size := by
  have ends (b : ℕ) : (endCols b).length = 8*b := by
    simp only [endCols,pairs,List.length_flatMap,List.map_ofFn,Function.comp_def]
    change (List.ofFn (fun _ : Fin b => 8)).sum=_
    simp [Nat.mul_comm]
  have entries (i j : Fin n) : (entry (address i j) (A i j)).cols.length=56 := rfl
  simp only [emitted,List.length_append,ends,middle,group,List.flatMap_cons,List.flatMap_nil,
    List.length_nil,Nat.add_zero,batchLen,entries,lengthLine hn,sum_add_distrib,←mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change 8 + 8*count n + (_ + ((_ + 128*rowLength n n.size)+(_ + 128*colLength n n.size))) +
    8*count n = _
  have formula : gateWidth n n.size = 8*(edgeCount n+1)+18*(2*(n*n)*n.size) := rfl
  rw [formula]; unfold edgeCount; rw [←swapCount hn]
  norm_cast
  ring

theorem actualWidthPolynomial {n} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (emitted A).length ≤ 3000*(n+1)^5 := by simpa [emittedWidth hn A] using compilerWidth n
#print axioms emittedWidth
end
end Frontier.Ising.Rectangle
