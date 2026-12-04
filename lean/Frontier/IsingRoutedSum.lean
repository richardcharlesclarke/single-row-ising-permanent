import Frontier.IsingEmbedding
import Frontier.IsingDigitAssembly
import Frontier.IsingSwapWord
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The addresses supplied to the actual routing words for every row, column
and binary digit. The register includes both rails of each encoded bit. -/
namespace Frontier.Ising.Assembly
open Finset Frontier.Ising.Filter
noncomputable section

private abbrev Slot (n ℓ : ℕ) := (Fin n × Fin n) ⊕ (Fin (2*n) × Fin ℓ)
private def loc {n ℓ} : Slot n ℓ → ℕ
  | .inl (i,j) => address i j
  | .inr (l,k) => aux n ℓ l.val k.val

private theorem uniqueSlot {n ℓ} : Function.Injective (@loc n ℓ) := by
  rintro (⟨i,j⟩|⟨l,k⟩) (⟨a,b⟩|⟨s,t⟩) h <;> simp only [loc] at h
  · obtain ⟨rfl,rfl⟩ := distinctEntries h
    rfl
  · have := (rowMajor i j).2.2
    have := (auxLayout s.isLt t.isLt).1
    omega
  · have := (rowMajor a b).2.2
    have := (auxLayout l.isLt k.isLt).1
    omega
  · have hl := auxLayout l.isLt k.isLt
    have hs := auxLayout s.isLt t.isLt
    rw [h] at hl
    have e : l=s := Fin.ext (hl.2.2.1.symm.trans hs.2.2.1)
    have f : k=t := Fin.ext (hl.2.2.2.symm.trans hs.2.2.2)
    cases e; cases f; rfl

private abbrev Labels (n ℓ : ℕ) := Fin n → Fin (2^ℓ)
def rowId {n} (i : Fin n) : Fin (2*n) := ⟨i.val,by have := i.isLt; omega⟩
def colId {n} (j : Fin n) : Fin (2*n) := ⟨n+j.val,by have := j.isLt; omega⟩
private def bit {n ℓ} (b : Selection n) (u v : Labels n ℓ) : Slot n ℓ → Bool
  | .inl (i,j) => decide (i ∈ b j)
  | .inr (l,k) =>
      if h : l.val < n then (v ⟨l.val,h⟩).val.testBit k.val
      else (u ⟨l.val-n,by have := l.isLt; omega⟩).val.testBit k.val

abbrev B (n ℓ : ℕ) := n*n+2*n*ℓ
private theorem locBound {n ℓ} (s : Slot n ℓ) : loc s < B n ℓ := by
  rcases s with ⟨i,j⟩|⟨l,k⟩
  · exact lt_of_lt_of_le (rowMajor i j).2.2 (Nat.le_add_right _ _)
  · exact (auxLayout l.isLt k.isLt).2.1

private def registerOf {n ℓ} (b : Selection n) (u v : Labels n ℓ) (a : Fin (B n ℓ)) :=
  Function.extend loc (bit b u v) (fun _ => false) a.val

-- Each consecutive rail pair encodes one bit. Row zero is the spectator.
def rails {count} (bits : Fin count → Bool) : State :=
  ⟨fun r => if h : r≠0 ∧ (r-1)/2<count then bits ⟨(r-1)/2,h.2⟩ else false,false⟩

private def packed {n ℓ} (b : Selection n) (u v : Labels n ℓ) : State :=
  rails (registerOf b u v)

private theorem readSlot {n ℓ} (b : Selection n) (u v : Labels n ℓ) (s : Slot n ℓ) :
    (packed b u v).bits (lead (loc s)) = bit b u v s := by
  simp [packed,rails,registerOf,lead,Nat.add_comm 1,locBound,uniqueSlot.extend_apply]

-- First two occupation weights are on the leading rails. The parity weight
-- reads the two *current port* bits after executing the adjacent swaps.
def routedExponent (k p q : ℕ) (s : State) : ℤ :=
  let w := run (route p q) s
  (2:ℤ)^k * (bval (s.bits (lead p)) + bval (s.bits (lead q)) -
    bval (xor (w.bits 1) (w.bits 2)))

def routedLine {n ℓ} (s : State) (l : Fin (2*n)) (entry : Fin n → Fin n × Fin n) :=
  ∑ k : Fin ℓ, ((-2 : ℤ)*(2:ℤ)^k.val*bval (s.bits (lead (aux n ℓ l.val k.val))) +
    ∑ x : Fin n, routedExponent k.val (address (entry x).1 (entry x).2) (aux n ℓ l.val k.val) s)

private theorem lineAt {n ℓ} (b : Selection n) (u v : Labels n ℓ) (l : Fin (2*n))
    (entry : Fin n → Fin n × Fin n) (sel : Finset (Fin n)) (label : Fin (2^ℓ))
    (he : ∀ x, bit b u v (.inl (entry x)) = decide (x∈sel))
    (hl : ∀ k : Fin ℓ, bit b u v (.inr (l,k)) = label.val.testBit k.val) :
    routedLine (ℓ:=ℓ) (packed b u v) l entry = lineExp sel label := by
  unfold routedLine lineExp
  apply sum_congr rfl; intro k _
  have eqAux := (readSlot b u v (.inr (l,k))).trans (hl k)
  dsimp only [loc] at eqAux
  simp only [eqAux,add_right_inj]
  apply sum_congr rfl; intro x _
  have en := (readSlot b u v (.inl (entry x))).trans (he x)
  have eLoc : loc (Sum.inl (entry x) : Slot n ℓ) = address (entry x).1 (entry x).2 := rfl
  rw [eLoc] at en
  have ltAddr := (rowMajor (entry x).1 (entry x).2).2.2
  have ltAux := (auxLayout l.isLt k.isLt).1
  have port := ports _ _ (lt_of_lt_of_le ltAddr ltAux) (packed b u v)
  simp only [routedExponent,port.1,port.2.1,en,eqAux,pairExp]

def routedSum {n ℓ} (A : Matrix (Fin n) (Fin n) ℂ) (η : ℂ) :=
  ∑ b : Selection n, ∑ u : Labels n ℓ, ∑ v : Labels n ℓ,
    let s := packed b u v
    (∏ j, ∏ i, if s.bits (lead (address i j)) then A i j else 1) *
    (∏ j : Fin n, η^(routedLine (ℓ:=ℓ) s (colId j) (fun i => (i,j)))) *
     ∏ i : Fin n, η^(routedLine (ℓ:=ℓ) s (rowId i) (fun j => (i,j)))

theorem routedSumPermanent {n : ℕ} (hn : 0<n) (η : ℂ)
    (root : IsPrimitiveRoot (η^2) (2^n.size)) (A : Matrix (Fin n) (Fin n) ℂ) :
    routedSum (ℓ:=n.size) A η = (2^n.size:ℂ)^(2*n)*A.permanent := by
  rw [←gateSumPermanent hn η root A]
  unfold routedSum gateSum
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro u _
  apply sum_congr rfl; intro v _
  have data (i j : Fin n) := readSlot b u v (.inl (i,j))
  simp only [loc,bit] at data
  have cols (j : Fin n) := lineAt b u v (colId j) (fun i => (i,j)) (b j) (u j)
    (fun _ => rfl) (fun k => by simp [bit,colId])
  have rows (i : Fin n) := lineAt b u v (rowId i) (fun j => (i,j)) (row b i) (v i)
    (fun j => by simp [bit,row]) (fun k => by simp [bit,rowId,i.isLt])
  simp only [data,decide_eq_true_eq,cols,rows,variableWeight]

-- Execute a list of operations in order, feeding each its predecessor's
-- entire signed register. Amplitudes multiply, including literal zero entries.
abbrev Gate := State → ℂ × State
def series : List Gate → Gate
  | [], s => (1,s)
  | f::fs, s =>
    let (a,t) := f s
    let (b,u) := series fs t
    (a*b,u)

theorem seriesFixed {ι} (xs : List ι) (g : ι → Gate) (v : ι → ℂ) (s : State)
    (h : ∀ i, g i s = (v i,s)) :
    series (xs.map g) s = ((xs.map v).prod,s) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [series,h,ih]

def loop {n} (g : Fin n → Gate) : Gate := series (List.ofFn g)

theorem loopFixed {n} (g : Fin n → Gate) (v : Fin n → ℂ) (s : State)
    (h : ∀ i, g i s = (v i,s)) : loop g s = (∏ i, v i,s) := by
  simpa [loop,List.map_ofFn,Function.comp_def,List.prod_ofFn] using
    seriesFixed (List.ofFn (id : Fin n → Fin n)) g v s h

def weight (η : ℂ) (p : ℕ) (e : ℤ) : Gate := fun s =>
  (η^(e*bval (s.bits (lead p))),s)

def triple (η : ℂ) (k p q : ℕ) : Gate :=
  let e := (2:ℤ)^k
  series [weight η p e, weight η q e,
    roundTrip p q (fun a b => η^(-e*bval (xor a b)))]

theorem tripleExact (η : ℂ) (nz : η≠0) (k p q : ℕ) (s : State) :
    triple η k p q s = (η^(routedExponent k p q s),s) := by
  simp only [triple,series,weight,roundTrip,undo,mul_one,routedExponent,←zpow_add₀ nz]
  congr 2
  ring

private theorem powers {n} (η : ℂ) (nz : η≠0) (e : Fin n → ℤ) :
    ∏ i, η^(e i) = η^(∑ i, e i) := by
  have combine (xs : Finset (Fin n)) : ∏ i ∈ xs, η^(e i) = η^(∑ i ∈ xs, e i) := by
    induction xs using Finset.induction_on with
    | empty => simp
    | insert a xs ha ih => simp [ha,ih,zpow_add₀ nz]
  exact combine univ

def lineProgram {n ℓ : ℕ} (η : ℂ) (l : Fin (2*n)) (entry : Fin n → Fin n × Fin n) : Gate :=
  loop fun k : Fin ℓ =>
    let q := aux n ℓ l.val k.val
    series [weight η q (-2*(2:ℤ)^k.val),
      loop fun x : Fin n => triple η k.val (address (entry x).1 (entry x).2) q]

private theorem lineProgramExact {n ℓ} (η : ℂ) (nz : η≠0) (l : Fin (2*n))
    (entry : Fin n → Fin n × Fin n) (s : State) :
    lineProgram (ℓ:=ℓ) η l entry s = (η^(routedLine (ℓ:=ℓ) s l entry),s) := by
  unfold lineProgram routedLine
  rw [←powers η nz]
  apply loopFixed
  intro k
  simp only [series,weight,loopFixed _ _ s (fun _ => tripleExact η nz _ _ _ s),
    powers η nz,mul_one,←zpow_add₀ nz]

def schedule {n ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (η : ℂ) : Gate :=
  series [loop fun i => loop fun j => fun s =>
      ((if s.bits (lead (address i j)) then A i j else 1),s),
    loop fun i : Fin n => lineProgram (ℓ:=ℓ) η (rowId i) (fun j => (i,j)),
    loop fun j : Fin n => lineProgram (ℓ:=ℓ) η (colId j) (fun i => (i,j))]

-- The outer sum uses exactly one copy of each prepared bit assignment.
def scheduleSum {n ℓ} (A : Matrix (Fin n) (Fin n) ℂ) (η : ℂ) :=
  ∑ b : Selection n, ∑ u : Labels n ℓ, ∑ v : Labels n ℓ,
    (schedule (ℓ:=ℓ) A η (packed b u v)).1

private theorem scheduleEq {n ℓ} (A : Matrix (Fin n) (Fin n) ℂ) (η : ℂ) (nz : η≠0) :
    scheduleSum (ℓ:=ℓ) A η = routedSum (ℓ:=ℓ) A η := by
  unfold scheduleSum routedSum
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro u _
  apply sum_congr rfl; intro v _
  dsimp only
  generalize packed b u v = s
  have entries (i : Fin n) := loopFixed (fun j s =>
    ((if s.bits (lead (address i j)) then A i j else 1),s)) _ s (fun _ => rfl)
  simp only [schedule,series,loopFixed _ _ s entries,
    loopFixed _ _ s (fun i : Fin n => lineProgramExact (ℓ:=ℓ) η nz (rowId i) (fun j => (i,j)) s),
    loopFixed _ _ s (fun j : Fin n => lineProgramExact (ℓ:=ℓ) η nz (colId j) (fun i => (i,j)) s),mul_one]
  rw [Finset.prod_comm (f := fun i j : Fin n =>
    if (s.bits (lead (address i j))) then A i j else 1)]
  ring

def compilerRoot (n : ℕ) : ℂ :=
  Complex.exp (2*Real.pi*Complex.I/(2*(2^n.size:ℕ):ℕ))

theorem schedulePermanent {n : ℕ} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) :
    scheduleSum (ℓ:=n.size) A (compilerRoot n) = (2^n.size:ℂ)^(2*n)*A.permanent := by
  have prim := Complex.isPrimitiveRoot_exp (2*(2^n.size)) (by positivity)
  have nz : compilerRoot n ≠ 0 := Complex.exp_ne_zero _
  rw [scheduleEq _ _ nz]
  apply routedSumPermanent hn
  exact prim.pow (by positivity) rfl

private abbrev Assign (n ℓ : ℕ) := Selection n × Labels n ℓ × Labels n ℓ
private def register {n ℓ} (x : Assign n ℓ) := registerOf x.1 x.2.1 x.2.2

private theorem labelEq {ℓ} {x y : Fin (2^ℓ)}
    (h : ∀ k : Fin ℓ, x.val.testBit k.val = y.val.testBit k.val) : x=y := by
  have e := digits ℓ x.val x.isLt
  simp_rw [h] at e
  rw [digits ℓ y.val y.isLt] at e
  exact Fin.ext (by exact_mod_cast e.symm)

private theorem registerBijection {n ℓ} : Function.Bijective (@register n ℓ) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · rintro ⟨b,u,v⟩ ⟨c,w,z⟩ eq
    have same (s : Slot n ℓ) : bit b u v s = bit c w z s := by
      have h := congrFun eq ⟨loc s,locBound s⟩
      simpa [register,registerOf,uniqueSlot.extend_apply] using h
    have data : b=c := by
      funext j; ext i
      simpa [bit] using same (.inl (i,j))
    have cols : u=w := by
      funext j; apply labelEq; intro k
      simpa [bit,colId] using same (.inr (colId j,k))
    have rows : v=z := by
      funext i; apply labelEq; intro k
      simpa [bit,rowId,i.isLt] using same (.inr (rowId i,k))
    subst c; subst w; subst z; rfl
  · simp only [Assign,Labels,Selection,B,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_finset,Fintype.card_fin,Fintype.card_bool,←pow_mul,←pow_add]
    congr 1; ring

-- The left side starts with one independently chosen Boolean per encoded
-- rail pair. The equivalence proves that labels do not skip or duplicate states.
theorem freeRegisterPermanent {n : ℕ} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (∑ x : Fin (n*n+2*n*n.size) → Bool,
      (schedule (ℓ:=n.size) A (compilerRoot n) (rails x)).1) =
    (2^n.size:ℂ)^(2*n)*A.permanent := by
  let e := Equiv.ofBijective (@register n n.size) registerBijection
  rw [←schedulePermanent hn A]
  have reindex := e.sum_comp (fun x => (schedule (ℓ:=n.size) A (compilerRoot n) (rails x)).1)
  rw [←reindex]
  simp [scheduleSum,Assign,Fintype.sum_prod_type,e,register,packed]

-- Vacuum input/output in occupation coordinates. The unscaled preparation
-- bond I+XX has one identity term and one term flipping both rails.
private def pairEnd (x y : Bool) : ℂ :=
  (if x=false ∧ y=false then 1 else 0) + (if !x=false ∧ !y=false then 1 else 0)

private def endWeight {c : ℕ} (spectator : Bool) (x y : Fin c → Bool) : ℂ :=
  (if spectator then 0 else 1) * ∏ p, pairEnd (x p) (y p)

private theorem weightExact {c : ℕ} (b : Bool) (x y : Fin c → Bool) :
    endWeight b x y = if b=false ∧ x=y then 1 else 0 := by
  have each (v w : Bool) : pairEnd v w = if v=w then 1 else 0 := by
    cases v <;> cases w <;> simp [pairEnd]
  cases b <;> simp [endWeight,each,Attack.productOfIdleBonds]

def fullRails {c : ℕ} (b : Bool) (x y : Fin c → Bool) : State :=
  ⟨fun r => if h : r≠0 ∧ (r-1)/2<c then
    (if r%2=1 then x else y) ⟨(r-1)/2,h.2⟩ else if r=0 then b else false,false⟩

theorem equalRails {c : ℕ} (x : Fin c → Bool) : fullRails false x x = rails x := by
  apply State.ext <;> simp [fullRails,rails]

private theorem scheduleRestores {n ℓ} (A : Matrix (Fin n) (Fin n) ℂ) (η : ℂ) (nz : η≠0) (s : State) :
    (schedule (ℓ:=ℓ) A η s).2 = s := by
  have entries (i : Fin n) := loopFixed (fun j s =>
    ((if s.bits (lead (address i j)) then A i j else 1),s)) _ s (fun _ => rfl)
  simp only [schedule,series,loopFixed _ _ s entries,
    loopFixed _ _ s (fun i : Fin n => lineProgramExact (ℓ:=ℓ) η nz (rowId i) (fun j => (i,j)) s),
    loopFixed _ _ s (fun j : Fin n => lineProgramExact (ℓ:=ℓ) η nz (colId j) (fun i => (i,j)) s)]

-- Read every occupied rail independently, including unequal pairs and a
-- nonzero spectator. Evaluate the closing bond on the *output* of the schedule.
def occupationEndSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :=
  let c := B n n.size
  ∑ b : Bool, ∑ x : Fin c → Bool, ∑ y : Fin c → Bool,
    let result := schedule (ℓ:=n.size) A (compilerRoot n) (fullRails b x y)
    endWeight b x y * result.1 * endWeight (result.2.bits 0)
      (fun p : Fin c => result.2.bits (lead p.val))
      (fun p : Fin c => result.2.bits (lead p.val+1))

theorem firstRail {c : ℕ} (b : Bool) (x y : Fin c → Bool) (p : Fin c) :
    (fullRails b x y).bits (lead p.val) = x p := by
  simp [fullRails,lead,Nat.add_comm 1,p.isLt]

theorem secondRail {c : ℕ} (b : Bool) (x y : Fin c → Bool) (p : Fin c) :
    (fullRails b x y).bits (lead p.val+1) = y p := by
  have e : (lead p.val)/2 = p.val := by unfold lead; omega
  have modEq : (lead p.val+1)%2 = 0 := by unfold lead; omega
  simp [fullRails,e,modEq,p.isLt]

theorem occupationEndPermanent {n : ℕ} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) :
    occupationEndSum A = (2^n.size:ℂ)^(2*n)*A.permanent := by
  rw [←freeRegisterPermanent hn A]
  have nz : compilerRoot n ≠ 0 := Complex.exp_ne_zero _
  unfold occupationEndSum
  simp only [scheduleRestores A _ nz,firstRail,secondRail]
  have spec {c : ℕ} (b : Bool) (x y : Fin c → Bool) : (fullRails b x y).bits 0=b := by
    simp [fullRails]
  simp [spec,weightExact,ite_mul,mul_ite,equalRails,eq_comm]

#print axioms occupationEndPermanent
#print axioms freeRegisterPermanent
end
end Frontier.Ising.Assembly
