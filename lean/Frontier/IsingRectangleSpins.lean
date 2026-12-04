import Frontier.IsingRectangleBounds
import Frontier.IsingFreeRectangle
namespace Frontier.Ising.Rectangle
open Frontier.Ising.Assembly Finset
noncomputable section
abbrev ColSpin (h : ℕ) := Fin h → Bool
def extend {h} (x : ColSpin h) : Config := fun r => if hr : r<h then x ⟨r,hr⟩ else false
def pack {b : ℕ} (z : Bool × (Fin b → Bool) × (Fin b → Bool)) : ColSpin (1+2*b) :=
  fun r => (fullRails z.1 z.2.1 z.2.2).bits r.val
private def lo {b} (i : Fin b) : Fin (1+2*b) := ⟨lead i.val,by unfold lead; have := i.isLt; omega⟩
private def hi {b} (i : Fin b) : Fin (1+2*b) := ⟨lead i.val+1,by unfold lead; have := i.isLt; omega⟩
private def zrow (b : ℕ) : Fin (1+2*b) := ⟨0,by omega⟩
def spinEquiv (b : ℕ) : (Bool × (Fin b → Bool) × (Fin b → Bool)) ≃ ColSpin (1+2*b) where
  toFun := pack
  invFun s := (s (zrow b), fun p => s (lo p), fun p => s (hi p))
  left_inv := by
    rintro ⟨z,l,r⟩
    have a : pack (z,l,r) (zrow b)=z := by simp [pack,zrow,fullRails]
    have lft (p : Fin b) : pack (z,l,r) (lo p)=l p := firstRail z l r p
    have rgt (p : Fin b) : pack (z,l,r) (hi p)=r p := secondRail z l r p
    simp [a,lft,rgt]
  right_inv := by
    intro s; funext r
    have hb := r.isLt
    by_cases zero : r.val=0
    · have eq : r=zrow b := Fin.ext zero
      subst r; simp [pack,zrow,fullRails]
    · have pos : (r.val-1)/2 < b := by omega
      have inside : r.val≠0 ∧ (r.val-1)/2<b := ⟨zero,pos⟩
      simp only [pack,fullRails,inside]
      split
      · split <;> apply congrArg s <;> apply Fin.ext <;> dsimp [lo,hi,lead] <;> omega
      · simp_all

theorem extendPack {b} (z : Bool) (l r : Fin b → Bool) :
    extend (pack (z,l,r)) = (fullRails z l r).bits := by
  funext j; by_cases h : j<1+2*b
  · simp [extend,h,pack]
  · have hz : j≠0 := by omega
    have off : ¬ (j-1)/2<b := by omega
    simp [extend,h,fullRails,hz,off]
theorem freeSites (b : ℕ) (u : Amp) : freeSum b u = ∑ x : ColSpin (1+2*b), u (extend x) := by
  rw [←(spinEquiv b).sum_comp (fun x => u (extend x))]
  simp [freeSum,spinEquiv,Fintype.sum_prod_type,extendPack]

def hbond (c : C) (j : ℕ) : ℂ := match c with
  | .H r z => if j=r then z else 0
  | _ => 0
def vbond (c : C) (j : ℕ) : ℂ := match c with
  | .V r z => if j=r then z else 1
  | _ => 1

private def changeBit {h} (r : Fin h) (y : ColSpin h) : ColSpin h := Function.update y r (!(y r))
private theorem differ {h} (r : Fin h) (y : ColSpin h) : changeBit r y ≠ y := by
  intro eq
  have v := congrFun eq r
  simp [changeBit] at v
private theorem extendChange {h} (r : Fin h) (y : ColSpin h) :
    extend (changeBit r y) = toggle r.val (extend y) := by
  funext j; by_cases hr : j=r.val
  · subst j; simp [extend,toggle,changeBit,r.isLt]
  · by_cases he : j<h
    · have ne : (⟨j,he⟩ : Fin h)≠r := by intro e; exact hr (congrArg Fin.val e)
      simp [extend,toggle,changeBit,hr,he,ne]
    · simp [extend,toggle,hr,he]

-- Horizontal transfer with one non-copy edge. This is a literal product of
-- edge weights on independent incoming and arriving physical spins.
private theorem sparseH {h} (r : Fin h) (z : ℂ) (x y : ColSpin h) :
    (∏ j : Fin h, if x j=y j then (1:ℂ) else if j=r then z else 0) =
      (if x=y then 1 else 0)+(if x=changeBit r y then z else 0) := by
  by_cases eq : x=y
  · subst x; simp [(differ r y).symm]
  by_cases flipped : x=changeBit r y
  · subst x
    rw [Finset.prod_eq_single r]
    · simp [changeBit]
    · intro j _ ne; simp [changeBit,ne]
    · simp
  have other : ∃ j, j≠r ∧ x j≠y j := by
    by_contra! same
    by_cases hr : x r=y r
    · apply eq; funext j; by_cases hj : j=r <;> simp_all
    · apply flipped; funext j
      by_cases hj : j=r
      · subst j; cases hx : x r <;> cases hy : y r <;> simp_all [changeBit]
      · simp [changeBit,hj,same j hj]
  obtain ⟨j,ne,no⟩ := other
  rw [Finset.prod_eq_zero (mem_univ j) (by simp [ne,no])]
  simp [eq,flipped]

theorem horizontalSum {h} (c : C) (ok : fits (h+1) c) (u : Amp) (y : ColSpin (h+1)) :
    (∑ x, horizontalWeight (fun j => hbond c j.val) x y * u (extend x)) =
      match c with
      | .H r z => u (extend y)+z*u (toggle r (extend y))
      | _ => u (extend y) := by
  cases c with
  | H r z =>
    let i : Fin (h+1) := ⟨r,ok⟩
    have ker (x : ColSpin (h+1)) : horizontalWeight (fun j => hbond (.H r z) j.val) x y =
        (if x=y then 1 else 0)+(if x=changeBit i y then z else 0) := by
      convert sparseH i z x y using 1
      unfold horizontalWeight
      apply prod_congr rfl; intro j _
      change (if x j=y j then 1 else if j.val=r then z else 0) = _
      simp [i,Fin.ext_iff]
    simp only [ker,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,extendChange]; rfl
  | idle | V =>
    have ker (x : ColSpin (h+1)) : horizontalWeight (fun _ => 0) x y =
        (if x=y then 1 else 0) := Attack.productOfIdleBonds x y
    simp [hbond,ker,ite_mul]

theorem fieldVerticalAt (t : ℂ) {h} (f : Fin (h+1)) (c : C) (ok : fits (h+1) c) (y : ColSpin (h+1)) :
    columnWeight f t (fun i => vbond c i.val) y =
      (if y f then t else 1)*(match c with
        | .V r z => if extend y r=extend y (r+1) then 1 else z
        | _ => 1) := by
  unfold columnWeight
  congr 1
  cases c with
  | V r z =>
    have hr : r<h := by change r+1<h+1 at ok; omega
    let i : Fin h := ⟨r,hr⟩
    rw [prod_eq_single i]
    · change (if y i.castSucc=y i.succ then 1 else if r=r then z else 1) = _
      simp [i,extend,show r<h+1 by omega,show r+1<h+1 by omega]
    · intro j _ hj
      have ne : j.val≠r := by intro he; exact hj (Fin.ext he)
      change (if _ then 1 else if j.val=r then z else 1)=1
      simp [ne]
    · simp
  | idle | H =>
    apply prod_eq_one; intro j _
    change (if _ then 1 else (1:ℂ))=1
    simp
theorem fieldVertical {h} (f : Fin (h+1)) (c : C) (ok : fits (h+1) c) (y : ColSpin (h+1)) :
    columnWeight f 2 (fun i => vbond c i.val) y =
      (if y f then 2 else 1)*(match c with
        | .V r z => if extend y r=extend y (r+1) then 1 else z
        | _ => 1) := fieldVerticalAt 2 f c ok y

def physSum (h : ℕ) (u : Amp) := ∑ y : ColSpin h, u (extend y)

def physAt (t : ℂ) (c : C) (u : Amp) (s : Config) := (if s 1 then t else 1)*base c u s
def runAt (t : ℂ) (cs : List C) (u : Amp) := cs.foldl (fun w c => physAt t c w) u

private def kernel (t : ℂ) {h} (f : Fin (h+1)) (c : C) (x y : ColSpin (h+1)) :=
  horizontalWeight (fun j => hbond c j.val) x y * columnWeight f t (fun j => vbond c j.val) y

private theorem consume (t : ℂ) {h} (f : Fin (h+1)) (hf : f.val=1) (c : C) (ok : fits (h+1) c)
    (u : Amp) (y : ColSpin (h+1)) :
    (∑ x, u (extend x)*kernel t f c x y) = physAt t c u (extend y) := by
  unfold kernel
  have re x : u (extend x)*(horizontalWeight (fun j => hbond c j.val) x y *
      columnWeight f t (fun j => vbond c j.val) y) =
      horizontalWeight (fun j => hbond c j.val) x y*u (extend x)*
        columnWeight f t (fun j => vbond c j.val) y := by ring
  simp_rw [re]
  rw [←sum_mul,horizontalSum c ok,fieldVerticalAt t f c ok]
  have field : extend y 1=y f := (congrArg (extend y) hf.symm).trans (by simp [extend,f.isLt])
  cases c <;> dsimp only [physAt,base] <;> rw [field] <;> ring

private theorem transferList (t : ℂ) {h} (f : Fin (h+1)) (hf : f.val=1) (cs : List C)
    (ok : bounded (h+1) cs) (u : Amp) :
    transfer cs.length (fun s => u (extend s)) (fun i => kernel t f (cs.get i)) =
      physSum (h+1) (runAt t cs u) := by
  induction cs generalizing u with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons,transfer]
    simp only [List.get_cons_zero,consume t f hf c (ok _ (by simp))]
    exact ih (fun g hg => ok _ (by simp [hg])) (physAt t c u)

-- Each column contains its physical field. The first column has free spins
-- and no incoming horizontal edge. Every edge ratio below is local to its
-- actual position. Assembly.freeRectangle is the paper's full spin sum.
def literal {h} (f : Fin (h+1)) (cs : List C) :=
  freeRectangle f 2 (Fin.cons (fun _ => 1) (fun i j => vbond (cs.get i) j.val))
      (fun i j => hbond (cs.get i) j.val)

def literalAt {h} (t : ℂ) (f : Fin (h+1)) (cs : List C) :=
  freeRectangle f t (Fin.cons (fun _ => 1) (fun i j => vbond (cs.get i) j.val))
      (fun i j => hbond (cs.get i) j.val)

theorem literalTransferAt (t : ℂ) {h} (f : Fin (h+1)) (hf : f.val=1) (cs : List C) (ok : bounded (h+1) cs) :
    literalAt t f cs = physSum (h+1) (runAt t (.idle::cs) (fun _ => 1)) := by
  unfold literalAt
  rw [freeRectangleTransfer]
  have init : columnWeight f t (fun _ => 1) = fun x => physAt t .idle (fun _ => 1) (extend x) := by
    funext x
    have step := fieldVerticalAt t f .idle (by trivial) x
    have fe : extend x 1=x f := (congrArg (extend x) hf.symm).trans (by simp [extend,f.isLt])
    simpa [vbond,physAt,base,fe] using step
  simp only [Fin.cons_zero,Fin.cons_succ,init]
  exact transferList t f hf cs ok (physAt t .idle (fun _ => 1))

theorem literalTransfer {h} (f : Fin (h+1)) (hf : f.val=1) (cs : List C) (ok : bounded (h+1) cs) :
    literal f cs = physSum (h+1) (runCols (.idle::cs) (fun _ => 1)) := literalTransferAt 2 f hf cs ok

end
end Frontier.Ising.Rectangle
