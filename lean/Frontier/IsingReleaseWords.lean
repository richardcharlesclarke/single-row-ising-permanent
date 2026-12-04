import Frontier.IsingReleaseSource
namespace Frontier.Ising.Release
open Complex Frontier.Ising.Port Frontier.Ising.Assembly Frontier.Ising.Rectangle
noncomputable section

theorem bondEq (c : C) : bond c = packet c := by norm_num [bond,suffix,packet,coeff]

theorem swapEq (r : ℕ) : swap r = twoCols r swapEdges := by
  simp only [swap,bondEq]; simp [twoCols,swapEdges,lifted,coeff]

theorem entryEq (p : ℕ) (x : ℂ) : entryWord (lead p) x = (entry p x).cols := by
  simp only [entryWord,bondEq]; simp [twoCols,entry,varEdges,lifted,coeff]

theorem offsetEq (n q : ℕ) (k : Fin n.size) :
    occupation (lead q) 1 ((digitPhase n k)^(-2:ℤ)) = (offset n q k).cols := by
  classical
  generalize hw : digitPhase n k ^ (-2:ℤ) = w
  unfold offset offsetValue
  rw [hw]
  by_cases h : w = -1 <;>
    simp [occupation,ordinary,exceptional,offsetEdges,h,twoCols,lifted,bondEq,coeff,ratio]

private theorem descendingEq (lo k : ℕ) : (List.range' lo k).reverse = down lo k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range'_concat,List.reverse_append,ih]; simp [down]

theorem orderedRoute (p q : ℕ) :
    descending (lead p-1) 0 ++ descending (lead q-1) 1 = route p q := by
  simp only [descending,descendingEq,route,Nat.sub_zero,Nat.sub_sub]

private def op : Fixed → Option C
  | .field => none
  | f => some (portLift (edgeOf f))

private theorem mapExpand (xs : List Fixed) :
    (xs.flatMap expand).map portLift = (xs.map op).flatMap expandOp := by
  have one (f : Fixed) : (expand f).map portLift = expandOp (op f) := by
    cases f <;> simp [expand,op,expandOp,bondEq,packet,cancelCols,portLift]
  induction xs with
  | nil => rfl
  | cons f xs ih => simp only [List.flatMap_cons,List.map_cons,List.map_append,one,ih]

theorem portEq {η : ℂ} (nz : η ≠ 0) (den : 1+η≠0) :
    ports 1 (η^(-1:ℤ)) = (core (ratio η)).map portLift := by
  have rat : ratio (η ^ (-1:ℤ)) = -(ratio η) := by
    have a : η + 1 ≠ 0 := by rwa [add_comm]
    simp only [ratio,zpow_neg_one]; field_simp; ring
  have ops : portOps (η^(-1:ℤ)) =
      before.map op ++ [some (C.H 1 (-(ratio η)))] ++ after.map op := by
    unfold portOps; rw [rat]; rfl
  simp only [ports,ite_true,parity,ops,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,core,List.map_append,mapExpand,expandOp,bondEq]
  rfl

theorem interactionEq {n p q : ℕ} (pq : p<q) (k : Fin n.size) :
    occupation (lead p) 1 (digitPhase n k) ++ occupation (lead q) 1 (digitPhase n k) ++
    pair p q 1 (digitPhase n k ^ (-1:ℤ)) = (interaction n p q k).cols := by
  have h := digitAllowed n k
  have nz : digitPhase n k ≠ -1 := by intro e; exact h.2 (by rw [e]; ring)
  have order : lead p < lead q := by unfold lead; omega
  have foldLead (j : ℕ) : 1+2*j=lead j := rfl
  simp only [pair,foldLead,min_eq_left order.le,max_eq_right order.le,ite_eq_right order.ne,
    orderedRoute,swapEq,swapPath,portEq h.1 h.2,
    occupation,ite_true,ite_eq_right nz,ordinary,bondEq,interaction,routedCols,List.append_assoc]

end
end Frontier.Ising.Release
