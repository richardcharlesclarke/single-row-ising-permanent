import Frontier.IsingFilter
import Mathlib.Data.Nat.Size

/-! Low-level phase bookkeeping: powers of one nonzero complex number are
represented by their integer exponents. A negative exponent is an inverse.
The two bit weights and routed parity are the three operations of the compiler. -/
namespace Frontier.Ising.Assembly
open Finset
open Frontier.Ising.Filter
noncomputable section

def bval (x : Bool) : ℤ := if x then 1 else 0

theorem digits (ℓ v : ℕ) (h : v < 2^ℓ) :
    (∑ k : Fin ℓ, (2:ℤ)^k.val * bval (v.testBit k.val)) = (v:ℤ) := by
  induction ℓ generalizing v with
  | zero =>
    have hv : v=0 := by simpa using h
    simp [hv]
  | succ ℓ ih =>
    rw [Fin.sum_univ_succ]
    have hv : v/2 < 2^ℓ := by rw [pow_succ] at h; omega
    have ihv := ih (v/2) hv
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,Nat.testBit_succ,pow_succ]
    simp_rw [show ∀ k : Fin ℓ, (2:ℤ)^k.val * 2 * bval ((v/2).testBit k.val) =
      2*((2:ℤ)^k.val * bval ((v/2).testBit k.val)) by intro k; ring]
    rw [←Finset.mul_sum,ihv]
    simp [bval,Nat.testBit_zero]; split <;> omega

def pairExp (k : ℕ) (a d : Bool) :=
  (2:ℤ)^k * (bval a + bval d - bval (xor a d))

theorem onePair (k : ℕ) (a d : Bool) :
    pairExp k a d = 2*(2:ℤ)^k * bval d * bval a := by
  cases a <;> cases d <;> simp [pairExp,bval] ; ring

-- A literal implementation of the offset and three on/off weights in one
-- line for one label digit, traversing *all* potential entries on that line.
def lineExp {n ℓ} (selected : Finset (Fin n)) (label : Fin (2^ℓ)) :=
  ∑ k : Fin ℓ, (-2*((2:ℤ)^k.val)*bval (label.val.testBit k.val) +
    ∑ i : Fin n, pairExp k.val (decide (i∈selected)) (label.val.testBit k.val))

theorem correctLine {n ℓ} (selected : Finset (Fin n)) (label : Fin (2^ℓ)) :
    lineExp selected label = 2*(selected.card-1:ℤ)*label.val := by
  have count : (∑ i : Fin n, bval (decide (i∈selected))) = (selected.card:ℤ) := by
    simp [bval]
  unfold lineExp
  simp_rw [onePair,←Finset.mul_sum,count]
  calc
    _ = ∑ k : Fin ℓ, 2*(selected.card-1:ℤ)*
        (2^k.val*bval (label.val.testBit k.val)) := by
          apply sum_congr rfl; intro k _; ring
    _ = _ := by rw [←mul_sum,digits ℓ label.val label.isLt]

-- Row-major addresses used by range(i*n,(i+1)*n) and range(j,n*n,n).
def address {n} (i j : Fin n) := i.val*n+j.val
theorem rowMajor {n} (i j : Fin n) :
    address i j / n = i.val ∧ address i j % n = j.val ∧ address i j < n*n := by
  have hn : 0<n := Nat.zero_lt_of_lt i.isLt
  refine ⟨?_,?_,?_⟩
  · simp [address,Nat.mul_comm i.val n,Nat.mul_add_div hn,Nat.div_eq_of_lt j.isLt]
  · simp [address,Nat.mod_eq_of_lt j.isLt]
  · calc
      _ < (i.val+1)*n := by unfold address; rw [Nat.add_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ i.isLt

theorem distinctEntries {n} {i j a b : Fin n} (h : address i j = address a b) :
    i=a ∧ j=b := by
  have hij := rowMajor i j
  have hab := rowMajor a b
  rw [h] at hij
  exact ⟨Fin.ext (hij.1.symm.trans hab.1),Fin.ext (hij.2.1.symm.trans hab.2.1)⟩

-- Line indices 0,...,2n-1 consist of rows, then columns. Each auxiliary
-- bit is fresh, has one digit address, and is disjoint from every entry.
def aux (n ℓ line digit : ℕ) := n*n + line*ℓ + digit

theorem auxLayout {n ℓ line digit : ℕ} (hl : line<2*n) (hd : digit<ℓ) :
    n*n ≤ aux n ℓ line digit ∧ aux n ℓ line digit < n*n+2*n*ℓ ∧
    (aux n ℓ line digit - n*n)/ℓ=line ∧ (aux n ℓ line digit-n*n)%ℓ=digit := by
  have hℓ : 0<ℓ := by omega
  have bound := Nat.mul_le_mul_right ℓ hl
  change (line+1)*ℓ ≤ (2*n)*ℓ at bound
  rw [Nat.add_mul,one_mul] at bound
  have diff : aux n ℓ line digit - n*n = line*ℓ+digit := by unfold aux; omega
  refine ⟨by unfold aux; omega,by unfold aux; omega,?_,?_⟩
  · simp [diff,Nat.mul_comm line ℓ,Nat.mul_add_div hℓ,Nat.div_eq_of_lt hd]
  · simp [diff,Nat.mod_eq_of_lt hd]

-- The input of a physical variable bond is its corresponding boolean;
-- every array entry appears once even when its coefficient is zero.
def variableWeight {n} (A : Matrix (Fin n) (Fin n) ℂ) (b : Selection n) :=
  ∏ j, ∏ i, if i∈b j then A i j else 1

theorem allVariables {n} (A : Matrix (Fin n) (Fin n) ℂ) (b : Selection n) :
    variableWeight A b = monomial A b := by
  classical
  unfold variableWeight monomial
  apply prod_congr rfl
  intro j _
  rw [←prod_filter]
  simp

-- Sum all prepared assignments after executing the entry weights and the
-- digit-phase loops. A label indexes its ℓ bits by their ordinary binary value.
def gateSum {n ℓ} (A : Matrix (Fin n) (Fin n) ℂ) (η : ℂ) :=
  ∑ b : Selection n, ∑ u : Fin n → Fin (2^ℓ), ∑ v : Fin n → Fin (2^ℓ),
    variableWeight A b *
      (∏ j, η^(lineExp (b j) (u j))) *
       ∏ i, η^(lineExp (row b i) (v i))

theorem gateSumPermanent {n : ℕ} (hn : 0<n) (η : ℂ) (root : IsPrimitiveRoot (η^2) (2^n.size))
    (A : Matrix (Fin n) (Fin n) ℂ) :
    gateSum (ℓ:=n.size) A η = (2^n.size:ℂ)^(2*n) * A.permanent := by
  have hℓ := Nat.size_pos.mpr hn
  have hm : 1 < 2^n.size := Nat.one_lt_two_pow hℓ.ne'
  have convert (s : Finset (Fin n)) (k : Fin (2^n.size)) :
      η^(lineExp s k) = factor (η^2) s.card k := by
    rw [correctLine]
    unfold factor
    rw [←zpow_natCast ((η^2) ^ ((s.card:ℤ)-1)),←zpow_mul]
    rw [←zpow_natCast η 2,←zpow_mul]
    congr 1; push_cast; ring
  unfold gateSum
  simp_rw [allVariables,convert]
  simpa using rawFourierPermanent root hm (Nat.lt_size_self n) A

#print axioms gateSumPermanent
end
end Frontier.Ising.Assembly
