import Frontier.IsingLocalAlgebra
import Frontier.IsingRectangleSchedule
namespace Frontier.Ising.Local
open Complex Frontier.Ising.Rectangle Frontier.Ising.Assembly Frontier.Ising.Port
noncomputable section
-- Only this comparison layer imports the mathematical specification.
-- Both the source reader and the column evaluator compile without it.
def readPhysical : Physical → C
  | .field => .idle
  | .h r z => .H r z
  | .v r z => .V r z

def packed (m : Mark) := (physical m).map readPhysical
def columns (rs : List Raw) : Option (List C) :=
  (run rs).toOption.map (fun ms => ms.flatMap packed)

theorem cancelExactList : cancelWeights = [1/3,-3/4,3,0,1/3,-3/4,3] := by norm_num [cancelWeights]
theorem initialExact : initial.map readPhysical = packet .idle := by simp [initial,cancel,cancelExactList,packet,readPhysical]
theorem unpackH (r : ℕ) (z : ℂ) : packed (some (.h r z)) = packet (.H r z) := by simp [packed,physical,cancel,cancelExactList,packet,readPhysical]
theorem unpackV (r : ℕ) (z : ℂ) : packed (some (.v r z)) = packet (.V r z) := by simp [packed,physical,cancel,cancelExactList,packet,readPhysical]
theorem appendColumns {xs ys : List Raw} {a b : List C} (hx : columns xs=some a) (hy : columns ys=some b) :
    columns (xs++ys) = some (a++b) := by
  unfold columns at *
  rw [runAppend]
  cases h : run xs <;> cases h' : run ys <;>
    simp_all [Except.toOption,joinResult,List.flatMap_append]

private theorem plusI : g 0 1 = I := rfl
private theorem minusI : g 0 (-1) = -I := by apply Complex.ext <;> simp [g]
private theorem zeroG : g 0 0 = 0 := rfl

theorem swapColumns (r : ℕ) : columns (swap r) = some (twoCols r swapEdges) := by
  simp [columns,Except.toOption,swapWord,H,V,plusI,minusI,unpackH,unpackV,twoCols,swapEdges,lifted]
theorem entryColumns (r : ℕ) (x : ℂ) : columns (entry r x true) = some (twoCols r (varEdges x)) := by
  simp [columns,Except.toOption,entryWord,H,V,plusI,minusI,unpackH,unpackV,twoCols,varEdges,lifted]
theorem occupationColumns (r : ℕ) (w : ℂ) : columns (occ r 1 w) = some (twoCols r (offsetEdges w)) := by
  by_cases h : w= -1
  · subst w
    norm_num [columns,Except.toOption,occExact,weights,offsetEdges,twoCols,lifted,H,plusI,unpackH]
  · have h' : 1+w ≠ 0 := by intro hz; apply h; linear_combination hz
    simp [columns,Except.toOption,occExact,weights,h',offsetEdges,h,twoCols,lifted,unpackH]

-- Compare fixed bonds using exact rational coefficients; the phase stays symbolic.
def fixedMark : Fixed → Mark
  | .field => none
  | .h r a b d => H (match r with | .top => 0 | .mid => 1 | .bot => 2) (a/d) (b/d)
  | .v r a b d => V (match r with | .upper => 0 | .lower => 1) (a/d) (b/d)

set_option maxRecDepth 16000 in
theorem beforeExact : preWord = before.map fixedMark := by norm_num [preWord,rotations,turnWord,rowHadWord,before,fixedMark,Kind.isX,Kind.isZ2,Kind.index]
set_option maxRecDepth 16000 in
theorem afterExact : postWord = after.map fixedMark := by norm_num [postWord,rotations,turnWord,rowHadWord,after,fixedMark,Kind.isX,Kind.isZ2,Kind.index]

private theorem coeffG (a b : ℤ) (d : ℕ) : g (a/d) (b/d) = coeff a b d := by
  apply Complex.ext <;> simp [g,coeff,Complex.div_re,Complex.div_im,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;>
    by_cases hd : (d:ℝ)=0 <;> first | solve | simp [hd] | solve | field_simp [hd]

private theorem fixedPhysical (f : Fixed) : packed (fixedMark f) = (expand f).map portLift := by
  cases f with
  | field => rfl
  | h r a b d => cases r <;> simp [fixedMark,H,unpackH,coeffG,expand,edgeOf,portLift,packet,cancelCols]
  | v r a b d => cases r <;> simp [fixedMark,V,unpackV,coeffG,expand,edgeOf,portLift,packet,cancelCols]
private theorem fixedList (fs : List Fixed) : (fs.map fixedMark).flatMap packed =
    (fs.flatMap expand).map portLift := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [List.map_cons,List.flatMap_cons,List.map_append,fixedPhysical,ih]

theorem portColumnsDirect (w : ℂ) (hw : 1+w≠0) :
    columns (ports 1 w) = some ((before.flatMap expand).map portLift ++
      packet (.H 1 (ratio w)) ++ (after.flatMap expand).map portLift) := by
  simp [columns,Except.toOption,portsExact,weights,hw,joinResult,beforeExact,afterExact,List.flatMap_append,
    fixedList,unpackH,ratio,List.append_assoc]
theorem phaseCore {η : ℂ} (nz : η≠0) (ok : 1+η≠0) :
    columns (ports 1 (η^(-1:ℤ))) = some ((core (ratio η)).map portLift) := by
  have d : 1+(η^(-1:ℤ))≠0 := by
    intro he; apply ok
    simp only [zpow_neg_one] at he
    linear_combination (norm := (field_simp [nz]; ring)) η*he
  have rat : ratio (η^(-1:ℤ)) = -ratio η := by
    have h : η+1≠0 := by rwa [add_comm]
    simp only [ratio,zpow_neg_one]; field_simp; ring
  rw [portColumnsDirect _ d,rat]
  simp only [core,List.map_append]; rfl

private theorem reverseDown (lo k : ℕ) : (List.range' lo k).reverse = down lo k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range'_concat,List.reverse_append,ih]; simp [down]

private theorem downRangeEq (a b : ℕ) : downRange a b = down (b+1) (a-b) := by
  rw [←reverseDown]
  apply List.ext_getElem
  · simp [downRange]
  · intro i h _
    have hi : i<a-b := by simpa [downRange] using h
    simp [downRange]; omega

theorem routingRows {p q : ℕ} (h : p<q) : pairRows p q = route p q := by
  have lt : 1+2*p ≤ 1+2*q := by omega
  simp only [pairRows,ite_eq_left lt,route,lead,downRangeEq,Nat.sub_zero,Nat.sub_sub]

private theorem loopCols (xs : List α) (f : α → List Raw) (g : α → List C)
    (h : ∀ x, columns (f x) = some (g x)) :
    columns (xs.flatMap f) = some (xs.flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact appendColumns (h x) ih

theorem pairColumns {p q : ℕ} (pq : p<q) {η : ℂ} (nz : η≠0) (ok : 1+η≠0) :
    (pair p q 1 (η^(-1:ℤ))).bind columns =
    some (swapPath (route p q) ++ (core (ratio η)).map portLift ++ swapPath (route p q).reverse) := by
  simp only [pair,ite_eq_right pq.ne,routingRows pq,Option.bind_some]
  exact appendColumns (appendColumns (loopCols _ _ _ swapColumns) (phaseCore nz ok))
    (loopCols _ _ _ swapColumns)

theorem singlePhaseColumns (r : ℕ) {η : ℂ} (ok : 1+η≠0) :
    columns (occ r 1 η) = some (packet (.H r (ratio η))) := by
  simp [columns,Except.toOption,occExact,weights,ok,ratio,unpackH]

def interactionRaw (p q : ℕ) (η : ℂ) : Option (List Raw) :=
  (pair p q 1 (η^(-1:ℤ))).map fun coreRaw =>
    occ (lead p) 1 η ++ occ (lead q) 1 η ++ coreRaw

theorem routedColumns {p q : ℕ} (pq : p<q) {η : ℂ} (nz : η≠0) (ok : 1+η≠0) :
    (interactionRaw p q η).bind columns = some (routedCols η p q) := by
  have hp := pairColumns pq nz ok
  unfold interactionRaw
  cases eq : pair p q 1 (η^(-1:ℤ)) with
  | none => rw [eq] at hp; contradiction
  | some raw =>
    rw [eq] at hp
    change columns (_ ++ _ ++ raw) = _
    simpa only [routedCols,List.append_assoc] using appendColumns
      (appendColumns (singlePhaseColumns (lead p) ok) (singlePhaseColumns (lead q) ok)) hp

theorem boundaryColumns (b : ℕ) : columns (boundary (1+2*b)) = some (endCols b) := by
  have count : (1+2*b-1-1+2-1)/2=b := by omega
  have rows : List.range' 1 b 2 = pairs b := by
    apply List.ext_getElem <;> simp [pairs,lead]
  have one (r : ℕ) : columns [Raw.v r 2 0] = some (packet (.V r 0)) := by
    norm_num [columns,Except.toOption,run,normalize,joinResult,unpackV]
  rw [boundary,count,rows,endCols]
  have same (xs : List ℕ) : xs.map (fun r => Raw.v r 2 0) = xs.flatMap (fun r => [Raw.v r 2 0]) := List.map_eq_flatMap
  rw [same]
  exact loopCols _ _ _ one

theorem compilerGates {n p q : ℕ} (pq : p<q) (k : Fin n.size) (x : ℂ) :
    columns (entry (lead p) x true) = some (Rectangle.entry p x).cols ∧
    columns (occ (lead q) 1 (offsetValue n k)) = some (offset n q k).cols ∧
    (interactionRaw p q (digitPhase n k)).bind columns = some (interaction n p q k).cols :=
  ⟨entryColumns _ _,occupationColumns _ _,routedColumns pq (digitAllowed n k).1 (digitAllowed n k).2⟩

-- Compose the direct reader with the mathematical interaction theorem.
-- This tests the data action, untouched wires and absolute multiplier together.
theorem gateAction {b p q : ℕ} (hpq : p<q) (hq : q<b) (η : ℂ)
    (nz : η≠0) (ok : 1+η≠0) (k : State) (hs : k.bits 0=false) :
    ∃ cs, (interactionRaw p q η).bind columns = some cs ∧
      runCols cs (signedMode (1+2*b) k) = fun s =>
      routeScale η p q*(if k.bits (lead p) && k.bits (lead q) then η^2 else 1) *
        signedMode (1+2*b) k s :=
  ⟨_,routedColumns hpq nz ok,routedMode hpq hq η ok k hs⟩

#print axioms gateAction
#print axioms compilerGates
#print axioms boundaryColumns
end
end Frontier.Ising.Local
