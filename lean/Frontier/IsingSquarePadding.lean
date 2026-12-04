import Frontier.IsingRectangleWidth

namespace Frontier.Ising.Padding
open Finset Frontier.Ising.Assembly
noncomputable section
-- Indices count intervals. A grid has rows+1 by cols+1 sites.
structure Grid where
  rows : ℕ
  cols : ℕ
  field : Fin (rows+1)
  V : Fin (cols+1) → Fin rows → ℂ
  H : Fin cols → Fin (rows+1) → ℂ

abbrev Grid.spin (g : Grid) := Fin (g.cols+1) → Fin (g.rows+1) → Bool
def edge (z : ℂ) (a b : Bool) : ℂ := if a=b then 1 else z
@[simp] theorem neutral (a b : Bool) : edge 1 a b = 1 := by simp [edge]
def onsite (t : ℂ) (b : Bool) := if b then t else 1
def Grid.column (g : Grid) (t : ℂ) (i : Fin (g.cols+1)) (x : Fin (g.rows+1) → Bool) :=
  onsite t (x g.field) * ∏ j, edge (g.V i j) (x j.castSucc) (x j.succ)
def Grid.link (g : Grid) (i : Fin g.cols) (x y : Fin (g.rows+1) → Bool) :=
  ∏ j, edge (g.H i j) (x j) (y j)
def Grid.weight (g : Grid) (t : ℂ) (s : g.spin) :=
  (∏ i, g.column t i (s i)) * ∏ i, g.link i (s i.castSucc) (s i.succ)
def Grid.Z (g : Grid) (t : ℂ) := ∑ s, g.weight t s

theorem freeSum (g : Grid) (t : ℂ) : g.Z t = freeRectangle g.field t g.V g.H := by
  unfold Grid.Z freeRectangle
  apply sum_congr rfl
  intro s _
  change (∏ i, g.column t i (s i)) * (∏ i, g.link i (s i.castSucc) (s i.succ)) =
    g.column t 0 (s 0) * ∏ i, (g.link i (s i.castSucc) (s i.succ) * g.column t i.succ (s i.succ))
  rw [Fin.prod_univ_succ (fun i => g.column t i (s i)), Finset.prod_mul_distrib]
  ring

abbrev below (g : Grid) : Grid :=
  ⟨g.rows+1,g.cols,g.field.castSucc,(fun i => Fin.snoc (g.V i) 1),(fun i => Fin.snoc (g.H i) 1)⟩

private theorem belowColumn (g : Grid) (t : ℂ) i (s : Fin (g.rows+1) → Bool) (b : Bool) :
    (below g).column t i (Fin.snoc s b) = g.column t i s := by
  unfold Grid.column below
  rw [Fin.prod_univ_castSucc]
  simp [-Fin.castSucc_succ,Fin.succ_castSucc]

private theorem belowLink (g : Grid) i (s u : Fin (g.rows+1) → Bool) (b c : Bool) :
    (below g).link i (Fin.snoc s b) (Fin.snoc u c) = g.link i s u := by
  unfold Grid.link below
  rw [Fin.prod_univ_castSucc]
  simp

private def belowSpins (g : Grid) :
    ((Fin (g.cols+1) → Bool) × g.spin) ≃ (below g).spin where
  toFun p := fun i => Fin.snoc (p.2 i) (p.1 i)
  invFun s := (fun i => s i (Fin.last _),fun i j => s i j.castSucc)
  left_inv := by intro p; rcases p with ⟨a,s⟩; apply Prod.ext <;> funext i <;> simp [below]
  right_inv := by
    intro s
    funext i j
    change Fin.snoc (α := fun _ : Fin (g.rows+2) => Bool) (fun j => s i j.castSucc) (s i (Fin.last _)) j = s i j
    induction j using Fin.lastCases
    · exact Fin.snoc_last ..
    · exact Fin.snoc_castSucc ..

theorem belowZ (g : Grid) (t : ℂ) : (below g).Z t = 2^(g.cols+1)*g.Z t := by
  unfold Grid.Z
  rw [← (belowSpins g).sum_comp, Fintype.sum_prod_type]
  simp [Grid.weight,belowSpins,belowColumn,belowLink]

-- At the right end all new vertical bonds are neutral. 'incoming' specifies
-- every horizontal bond entering that final column, including the witness.
abbrev right (g : Grid) (incoming : Fin (g.rows+1) → ℂ) : Grid :=
  ⟨g.rows,g.cols+1,g.field,Fin.snoc g.V (fun _ => 1),Fin.snoc g.H incoming⟩

private theorem rightWeight (g : Grid) (t : ℂ) (incoming : Fin (g.rows+1) → ℂ)
    (s : g.spin) (y : Fin (g.rows+1) → Bool) :
    (right g incoming).weight t (Fin.snoc (α := fun _ : Fin (g.cols+2) => Fin (g.rows+1) → Bool) s y) = g.weight t s *
      (onsite t (y g.field) * ∏ j, edge (incoming j) (s (Fin.last _) j) (y j)) := by
  unfold Grid.weight Grid.column Grid.link right
  conv_lhs => lhs; rw [Fin.prod_univ_castSucc]
  conv_lhs => rhs; rw [Fin.prod_univ_castSucc]
  simp [-Fin.castSucc_succ,Fin.succ_castSucc]
  ring

-- A final column can be summed with the preceding column held arbitrary.
private theorem extendZ (g : Grid) (t c : ℂ) (incoming : Fin (g.rows+1) → ℂ)
    (step : ∀ x : Fin (g.rows+1) → Bool, (∑ y : Fin (g.rows+1) → Bool,
      onsite t (y g.field) * ∏ j, edge (incoming j) (x j) (y j)) = c) :
    (right g incoming).Z t = c*g.Z t := by
  unfold Grid.Z
  let e : ((Fin (g.rows+1) → Bool) × g.spin) ≃ (right g incoming).spin := Fin.snocEquiv (fun _ : Fin (g.cols+2) => Fin (g.rows+1) → Bool)
  rw [←e.sum_comp ((right g incoming).weight t),
    Fintype.sum_prod_type, Finset.sum_comm, mul_sum]
  apply sum_congr rfl; intro s _
  change (∑ y, (right g incoming).weight t (Fin.snoc (α := fun _ : Fin (g.cols+2) => Fin (g.rows+1) → Bool) s y)) = _
  simp_rw [rightWeight]
  rw [←mul_sum,step,mul_comm]


def witness (r : Fin n) (z : ℂ) (j : Fin n) : ℂ := if j=r then z else 1

private theorem lastColumnSum {n : ℕ} (field wire : Fin n) (apart : field ≠ wire)
    (t z : ℂ) (x : Fin n → Bool) :
    (∑ y : Fin n → Bool, onsite t (y field) * ∏ j, edge (witness wire z j) (x j) (y j)) =
      2^(n-2)*(1+t)*(1+z) := by
  classical
  let localWeight (j : Fin n) (b : Bool) :=
    (if j=field then onsite t b else 1) * edge (witness wire z j) (x j) b
  have factor (y : Fin n → Bool) :
      onsite t (y field) * (∏ j, edge (witness wire z j) (x j) (y j)) =
        ∏ j, localWeight j (y j) := by
    simp only [localWeight,prod_mul_distrib]; simp
  simp_rw [factor]
  rw [←Fintype.prod_sum]
  let f := fun j => ∑ b : Bool, localWeight j b
  change (∏ j, f j) = _
  have hw : wire ∈ (univ : Finset (Fin n)).erase field := by simp [apart.symm]
  rw [←univ.prod_erase_mul f (mem_univ field), ←(univ.erase field).prod_erase_mul f hw]
  have rest : (∏ j ∈ (univ.erase field).erase wire, f j) = 2^(n-2) := by
    calc
      _ = ∏ _j ∈ ((univ : Finset (Fin n)).erase field).erase wire, (2:ℂ) := by
        apply prod_congr rfl; intro j hj
        simp only [mem_erase,mem_univ,and_true] at hj
        norm_num [f,localWeight,witness,hj]
      _ = _ := by simp [card_erase_of_mem hw,Nat.sub_sub]
  rw [rest]
  have fld : f field=1+t := by simp [f,localWeight,witness,apart,onsite,add_comm]
  have wr : f wire=1+z := by cases xw : x wire <;> simp [f,localWeight,witness,apart.symm,edge,xw,add_comm]
  rw [fld,wr]; ring

theorem witnessZ (g : Grid) (wire : Fin (g.rows+1)) (apart : g.field ≠ wire) (t z : ℂ) :
    (right g (witness wire z)).Z t = (2^(g.rows+1-2)*(1+t)*(1+z))*g.Z t :=
  extendZ g _ _ _ (lastColumnSum _ _ apart _ _)

theorem rightZ (g : Grid) (t : ℂ) :
    (right g (fun _ => 1)).Z t = (2^g.rows*(1+t))*g.Z t := by
  apply extendZ
  intro x
  simp only [neutral,prod_const_one,mul_one]
  let f (j : Fin (g.rows+1)) (b : Bool) := if j=g.field then onsite t b else 1
  have prod (y : Fin (g.rows+1) → Bool) : onsite t (y g.field) = ∏ j, f j (y j) := by simp [f]
  simp_rw [prod]
  rw [←Fintype.prod_sum,←univ.prod_erase_mul (fun j => ∑ b, f j b) (mem_univ g.field)]
  have rest : (∏ j ∈ univ.erase g.field, ∑ b, f j b) =
      ∏ _j ∈ (univ : Finset (Fin (g.rows+1))).erase g.field, (2:ℂ) := by
    apply prod_congr rfl; intro j hj
    have ne := (mem_erase.mp hj).1
    norm_num [f,ne]
  rw [rest]
  simp [f,onsite,add_comm]

-- Reverse the row order, including the vertical edge endpoints.
def flip (g : Grid) : Grid :=
  ⟨g.rows,g.cols,g.field.rev,(fun i j => g.V i j.rev),(fun i j => g.H i j.rev)⟩
private def flipSpin (g : Grid) : g.spin ≃ (flip g).spin where
  toFun s i j := s i j.rev
  invFun s i j := s i j.rev
  left_inv := by intro s; funext i j; exact congrArg (s i) (Fin.rev_rev j)
  right_inv := by intro s; funext i j; exact congrArg (s i) (Fin.rev_rev j)

private theorem swapEdge (z : ℂ) (a b : Bool) : edge z a b = edge z b a := by simp [edge,eq_comm]
theorem flipZ (g : Grid) (t : ℂ) : (flip g).Z t = g.Z t := by
  unfold Grid.Z
  rw [←(flipSpin g).sum_comp]
  apply sum_congr rfl; intro s _
  apply congrArg₂ (·*·) <;> apply prod_congr rfl <;> intro i _
  · change onsite t (s i g.field.rev.rev) * (∏ j : Fin g.rows, edge (g.V i j.rev)
      (s i j.castSucc.rev) (s i j.succ.rev)) = _
    simp only [Grid.column,Fin.rev_rev,Fin.rev_castSucc,Fin.rev_succ]
    congr 1
    rw [← Equiv.prod_comp (Fin.revPerm (n:=g.rows))
      (fun j => edge (g.V i j) (s i j.castSucc) (s i j.succ))]
    apply prod_congr rfl; intro j _; exact swapEdge ..
  · exact Equiv.prod_comp (Fin.revPerm (n:=g.rows+1))
      (fun j => edge (g.H i j) (s i.castSucc j) (s i.succ j))

def rowsAfter (g : Grid) : ℕ → Grid
  | 0 => g
  | k+1 => below (rowsAfter g k)
def colsAfter (g : Grid) : ℕ → Grid
  | 0 => g
  | k+1 => right (colsAfter g k) (fun _ => 1)
@[simp] theorem rowsAfter_rows (g : Grid) (k : ℕ) : (rowsAfter g k).rows = g.rows+k := by
  induction k <;> simp [rowsAfter,below, Nat.add_assoc, *]
@[simp] theorem rowsAfter_cols (g : Grid) (k : ℕ) : (rowsAfter g k).cols = g.cols := by
  induction k <;> simp [rowsAfter,below, *]
@[simp] theorem rowsAfter_field (g : Grid) (k : ℕ) : (rowsAfter g k).field.val = g.field.val := by
  induction k <;> simp [rowsAfter,below, *]
@[simp] theorem colsAfter_rows (g : Grid) (k : ℕ) : (colsAfter g k).rows = g.rows := by
  induction k <;> simp [colsAfter,right, *]
@[simp] theorem colsAfter_cols (g : Grid) (k : ℕ) : (colsAfter g k).cols = g.cols+k := by
  induction k <;> simp [colsAfter,right, Nat.add_assoc, *]
@[simp] theorem colsAfter_field (g : Grid) (k : ℕ) : (colsAfter g k).field.val = g.field.val := by
  induction k <;> simp [colsAfter,right, *]
theorem rowsAfterZ (g : Grid) (t : ℂ) (k : ℕ) :
    (rowsAfter g k).Z t = (2^(g.cols+1))^k*g.Z t := by
  induction k with
  | zero => simp [rowsAfter]
  | succ k ih => rw [rowsAfter,belowZ,ih,rowsAfter_cols,pow_succ]; ring
theorem colsAfterZ (g : Grid) (t : ℂ) (k : ℕ) :
    (colsAfter g k).Z t = (2^g.rows*(1+t))^k*g.Z t := by
  induction k with
  | zero => simp [colsAfter]
  | succ k ih => rw [colsAfter,rightZ,ih,colsAfter_rows,pow_succ]; ring

-- First add 'a' rows above and 'b' below. Add at least one neutral column
-- before the last one, placing both endpoints of the witness in fresh columns.
def placeRows (g : Grid) (a b : ℕ) := rowsAfter (flip (rowsAfter (flip g) a)) b
@[simp] theorem placeRows_rows (g : Grid) (a b : ℕ) : (placeRows g a b).rows = g.rows+a+b := by
  simp [placeRows,flip]
@[simp] theorem placeRows_cols (g : Grid) (a b : ℕ) : (placeRows g a b).cols = g.cols := by
  simp [placeRows,flip]
@[simp] theorem placeRows_field (g : Grid) (a b : ℕ) : (placeRows g a b).field.val = g.field.val+a := by
  have := g.field.isLt
  simp [placeRows,flip,Fin.rev]; omega
theorem placeRowsZ (g : Grid) (t : ℂ) (a b : ℕ) :
    (placeRows g a b).Z t = (2^(g.cols+1))^(a+b)*g.Z t := by
  simp only [placeRows,rowsAfterZ,flipZ]
  change (2^((rowsAfter (flip g) a).cols+1))^b *
    ((2^(g.cols+1))^a*g.Z t) = _
  rw [rowsAfter_cols,pow_add _ a b]
  change (2^(g.cols+1))^b * ((2^(g.cols+1))^a * g.Z t) = _
  ring

def beforeLast (g : Grid) (a b c : ℕ) := colsAfter (placeRows g a b) (c+1)
def padded (g : Grid) (a b c : ℕ) (z : ℂ) :=
  right (beforeLast g a b c) (witness 0 z)
def unfielded (g : Grid) (a b c : ℕ) := (g.cols+1)*(a+b)+(g.rows+a+b)*(c+2)
def factor (g : Grid) (a b c : ℕ) (t : ℂ) := 2^(unfielded g a b c)*(1+t)^(c+2)

theorem neutralFactor (g : Grid) (a b c : ℕ) (t : ℂ) :
    (colsAfter (placeRows g a b) (c+2)).Z t = factor g a b c t * g.Z t := by
  rw [colsAfterZ,placeRowsZ,placeRows_rows]
  simp only [factor,unfielded,pow_add _ ((g.cols+1)*(a+b)) _,mul_pow,←pow_mul]
  ring

theorem adjustedFactor (g : Grid) (a b c : ℕ) (t z : ℂ) (hf : 0<g.field.val+a) :
    (padded g a b c z).Z t = (1+z)/2 * (factor g a b c t * g.Z t) := by
  let p := beforeLast g a b c
  have hp : 0<p.field.val := by simpa [p,beforeLast] using hf
  have ne : p.field ≠ 0 := fun e => by simp [e] at hp
  have rowsPos : 0<p.rows := by have := p.field.isLt; omega
  have two : (2:ℂ)^(p.rows+1-2)*2 = 2^p.rows := by
    rw [←pow_succ]; congr 1; omega
  rw [←neutralFactor]
  change (right p (witness 0 z)).Z t = (1+z)/2 * (right p (fun _ => 1)).Z t
  rw [witnessZ p 0 ne,rightZ,←two]
  ring

-- Coordinates are zero based. For a field near the bottom, construct from
-- the nearer boundary and then reverse the row order of the whole square.
def near (N k : ℕ) := min k (N-1-k)
def aboveCount (N k : ℕ) := near N k - 1
def belowCount (g : Grid) (N k : ℕ) := N - (g.rows+1+aboveCount N k)
def spare (g : Grid) (N : ℕ) := N - (g.cols+1+2)
def square (g : Grid) (N k : ℕ) (z : ℂ) : Grid :=
  let pad := padded g (aboveCount N k) (belowCount g N k) (spare g N) z
  if k ≤ N-1-k then pad else flip pad

structure Fits (g : Grid) (N k : ℕ) : Prop where
  second : g.field.val=1
  upper : 1≤k
  lower : k+2≤N
  height : 2*(g.rows+1)+6≤N
  width : g.cols+1+3≤N

private theorem sizes {g : Grid} {N k : ℕ} (fit : Fits g N k) :
    g.rows+1+aboveCount N k+belowCount g N k=N ∧
    g.cols+1+(spare g N+2)=N ∧
    g.field.val+aboveCount N k=near N k := by
  rcases fit with ⟨f,u,l,h,w⟩
  simp only [aboveCount,belowCount,near,spare]
  omega

theorem squareGeometry {g : Grid} {N k : ℕ} (fit : Fits g N k) (z : ℂ) :
    (square g N k z).rows+1=N ∧ (square g N k z).cols+1=N ∧
    (square g N k z).field.val=k := by
  obtain ⟨r,w,f⟩ := sizes fit
  have := fit.lower
  dsimp only [square]
  by_cases small : k ≤ N-1-k
  · rw [ite_eq_left small]
    simp only [padded,right,beforeLast,colsAfter_rows,colsAfter_cols,colsAfter_field,
      placeRows_rows,placeRows_cols,placeRows_field]
    unfold near at f; omega
  · rw [ite_eq_right small]
    simp only [flip,padded,right,beforeLast,Fin.rev,colsAfter_rows,colsAfter_cols,colsAfter_field,
      placeRows_rows,placeRows_cols,placeRows_field]
    unfold near at f; omega

def padFactor (g : Grid) (N : ℕ) (t : ℂ) : ℂ :=
  2^(N*N-(g.rows+1)*(g.cols+1)-(N-(g.cols+1))) * (1+t)^(N-(g.cols+1))

theorem squareFactor {g : Grid} {N k : ℕ} (fit : Fits g N k) (t z : ℂ) :
    (square g N k z).Z t = (1+z)/2 * (padFactor g N t * g.Z t) := by
  obtain ⟨r,w,f⟩ := sizes fit
  have hf : 0<g.field.val+aboveCount N k := by rw [fit.second]; omega
  have cols : spare g N+2=N-(g.cols+1) := by omega
  have sites : unfielded g (aboveCount N k) (belowCount g N k) (spare g N) +
      (g.rows+1)*(g.cols+1)+(spare g N+2)=N*N := by
    calc
      _ = (g.rows+1+aboveCount N k+belowCount g N k)*(g.cols+1+(spare g N+2)) := by unfold unfielded; ring
      _ = _ := by rw [r,w]
  have u : unfielded g (aboveCount N k) (belowCount g N k) (spare g N) =
      N*N-(g.rows+1)*(g.cols+1)-(N-(g.cols+1)) := by omega
  have mult : factor g (aboveCount N k) (belowCount g N k) (spare g N) t =
      padFactor g N t := by simp only [factor,padFactor,u,cols]
  unfold square
  split <;> simp only [flipZ,adjustedFactor _ _ _ _ _ _ hf,mult]

theorem neutralSquare {g : Grid} {N k : ℕ} (fit : Fits g N k) (t : ℂ) :
    (square g N k 1).Z t = padFactor g N t * g.Z t := by rw [squareFactor fit]; ring

def correction (g : Grid) (N : ℕ) (t C : ℂ) := 2/(padFactor g N t*C)-1

theorem removeScale {g : Grid} {N k : ℕ} (fit : Fits g N k) (t C P : ℂ)
    (ht : 1+t≠0) (hc : C≠0) (rect : g.Z t=C*P) :
    (square g N k (correction g N t C)).Z t = P := by
  have nonzero : padFactor g N t ≠ 0 := by
    unfold padFactor
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ ht)
  rw [squareFactor fit,rect,correction]; field_simp; ring

open Frontier.Ising.Rectangle
def compiled {n : ℕ} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) : Grid :=
  let cs := (emitted A).tail
  ⟨2*count n,cs.length,fieldRow hn,Fin.cons (fun _ => 1) (fun i j => vbond (cs.get i) j.val),
    fun i j => hbond (cs.get i) j.val⟩
theorem compiledZ {n : ℕ} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (compiled hn A).Z 2=manuscriptScale n*A.permanent :=
  (freeSum _ _).trans (spinRectanglePermanent hn A)

-- The side and the only adjustable padding weight are independent of the entries.
def side (n : ℕ) := max (gateWidth n n.size+3) (2*(2*count n+1)+6)
theorem sideBound (n : ℕ) : side n ≤ 3000*(n+1)^5+3 := by
  apply max_le
  · exact Nat.add_le_add_right (compilerWidth n) 3
  · have digits : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    have cross := Nat.mul_le_mul_left (2*n) digits
    unfold count
    nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^4),Nat.zero_le (n^5)]

def squareScale (n N : ℕ) : ℂ :=
  2^(N*N-(2*count n+1)*gateWidth n n.size-(N-gateWidth n n.size)) *
  3^(N-gateWidth n n.size)*manuscriptScale n

private theorem compiledWidth {n : ℕ} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (compiled hn A).cols+1=gateWidth n n.size := by
  have h : (emitted A).tail.length+1=(emitted A).length := rfl
  exact h.trans (emittedWidth hn A)

theorem squarePermanent {n N k : ℕ} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ)
    (room : side n ≤ N) (interior : 1≤k ∧ k+2≤N) :
    let S := square (compiled hn A) N k (2/squareScale n N-1)
    S.rows+1=N ∧ S.cols+1=N ∧ S.field.val=k ∧ S.Z 2=A.permanent := by
  let g := compiled hn A
  have width := compiledWidth hn A
  obtain ⟨w,r⟩ := max_le_iff.mp room
  have fit : Fits g N k := ⟨rfl,interior.1,interior.2,r,by simpa [g,width] using w⟩
  have c : correction g N 2 (manuscriptScale n)=2/squareScale n N-1 := by
    unfold correction padFactor squareScale
    change 2 / ((2^(N*N-(2*count n+1)*((compiled hn A).cols+1)-(N-((compiled hn A).cols+1))) *
      (1+2:ℂ)^(N-((compiled hn A).cols+1))) * manuscriptScale n) - 1 = _
    rw [width]; norm_num
  obtain ⟨rows,cols,f⟩ := squareGeometry fit (2/squareScale n N-1)
  refine ⟨rows,cols,f,?_⟩
  rw [←c]
  exact removeScale fit 2 _ _ (by norm_num) (scaleNonzero _) (compiledZ hn A)

#print axioms neutralSquare
#print axioms squarePermanent
end
end Frontier.Ising.Padding
