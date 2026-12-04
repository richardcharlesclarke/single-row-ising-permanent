import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring

/-! The Fourier filter after summing its independent row/column labels.
A selection maps each column j to the subset of rows selected in column j. -/
namespace Frontier.Ising.Filter
open Finset
noncomputable section

def filterSum (m : ℕ) (ζ : ℂ) (s : ℕ) : ℂ :=
  ∑ k ∈ range m, (ζ ^ ((s : ℤ)-1))^k

theorem oneLine {m s : ℕ} {ζ : ℂ} (root : IsPrimitiveRoot ζ m)
    (hm : 1 < m) (hs : s < m) :
    filterSum m ζ s = if s=1 then (m : ℂ) else 0 := by
  by_cases h : s=1
  · subst s; simp [filterSum]
  simp only [h, ↓reduceIte]
  let q := ζ ^ ((s : ℤ)-1)
  have hq : q ≠ 1 := by
    intro e
    have dvd := (root.zpow_eq_one_iff_dvd _).mp e
    rcases dvd with ⟨k,hk⟩
    rcases lt_trichotomy k 0 with neg|eq|pos
    · have hh : (m:ℤ)*k ≤ (m:ℤ)*(-1) := by gcongr; omega
      omega
    · simp [eq] at hk; omega
    · have hh : (m:ℤ)*1 ≤ (m:ℤ)*k := by gcongr; omega
      omega
  have hpow : q ^ m = 1 := by
    change (ζ ^ ((s:ℤ)-1))^m = 1
    rw [←zpow_natCast,←zpow_mul,mul_comm,zpow_mul,zpow_natCast,root.pow_eq_one,one_zpow]
  change (∑ k ∈ range m, q^k) = 0
  apply eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero_of_ne hq.symm)
  rw [mul_neg_geom_sum,hpow,sub_self]

-- Loss of the -1 offset would let an empty row through with full weight.
theorem emptyRowDetectsMissingOffset {m} {ζ : ℂ} (root : IsPrimitiveRoot ζ m) (hm : 1<m) :
    filterSum m ζ 0 = 0 ∧ (∑ k ∈ range m, (ζ^(0:ℤ))^k) = (m:ℂ) ∧ (m:ℂ) ≠ 0 := by
  constructor
  · simpa using oneLine root hm (show 0<m by omega)
  · constructor
    · simp
    · exact_mod_cast (show m ≠ 0 by omega)

abbrev Selection (n : ℕ) := Fin n → Finset (Fin n)
def row {n} (b : Selection n) (i : Fin n) := univ.filter fun j => i ∈ b j
def encode {n} (σ : Equiv.Perm (Fin n)) : Selection n := fun j => {σ j}
def valid {n} (b : Selection n) := (∀ j, (b j).card = 1) ∧ ∀ i, (row b i).card=1

local instance {n} (b : Selection n) : Decidable (valid b) := Classical.propDecidable _

private theorem encodedRow {n} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    row (encode σ) i = {σ.symm i} := by
  ext j; simp [row,encode,eq_comm,Equiv.eq_symm_apply]

theorem valid_iff {n} (b : Selection n) : valid b ↔ ∃ σ, encode σ = b := by
  constructor
  · rintro ⟨cols, rows⟩
    choose f hf using fun j => card_eq_one.mp (cols j)
    have onto : Function.Surjective f := by
      intro i
      obtain ⟨j,hj⟩ := card_eq_one.mp (rows i)
      have mem : j ∈ row b i := by rw [hj]; simp
      have hit : i ∈ b j := (mem_filter.mp mem).2
      rw [hf j,mem_singleton] at hit
      exact ⟨j,hit.symm⟩
    let σ := Equiv.ofBijective f ((Finite.surjective_iff_bijective).mp onto)
    exact ⟨σ,funext fun j => (hf j).symm⟩
  · rintro ⟨σ,rfl⟩
    exact ⟨fun j => by simp [encode],fun i => by simp [encodedRow]⟩

def monomial {n} (A : Matrix (Fin n) (Fin n) ℂ) (b : Selection n) :=
  ∏ j, ∏ i ∈ b j, A i j

-- Every selection, including the empty one, is in the sum.
def multiplier {n} (b : Selection n) (f : ℕ → ℂ) :=
  (∏ j, f (b j).card) * ∏ i, f (row b i).card

private theorem multiplier_exact {n m} {ζ : ℂ} (root : IsPrimitiveRoot ζ m)
    (hm : 1<m) (hn : n<m) (b : Selection n) :
    multiplier b (filterSum m ζ) = if valid b then (m:ℂ)^(2*n) else 0 := by
  classical
  have line (S : Finset (Fin n)) := oneLine root hm (lt_of_le_of_lt (by simpa using card_le_univ S) hn)
  unfold multiplier
  simp only [line]
  by_cases ok : valid b
  · simp [ok,ok.1,ok.2,two_mul,pow_add]
  simp only [ok, ↓reduceIte]
  by_cases cols : ∀ j, (b j).card=1
  · have bad : ∃ i, (row b i).card ≠ 1 := by simpa [valid,cols] using ok
    obtain ⟨i,hi⟩ := bad
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])
  · obtain ⟨j,hj⟩ := Classical.not_forall.mp cols
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (mem_univ j) (by simp [hj])) _

theorem filteredPermanent {n m} {ζ : ℂ} (root : IsPrimitiveRoot ζ m)
    (hm : 1<m) (hn : n<m) (A : Matrix (Fin n) (Fin n) ℂ) :
    (∑ b : Selection n, monomial A b * multiplier b (filterSum m ζ)) =
      (m:ℂ)^(2*n) * A.permanent := by
  classical
  simp_rw [multiplier_exact root hm hn, mul_ite, mul_zero]
  rw [←sum_filter]
  have selections : univ.filter (@valid n) = univ.image (@encode n) := by
    ext b; simp [valid_iff]
  rw [selections, sum_image]
  · simp [monomial, encode, Matrix.permanent, Finset.mul_sum, mul_comm]
  · intro σ _ τ _ he
    apply Equiv.ext
    intro j
    simpa [encode] using congrFun he j

-- Undo the independent sums explicitly. Each assignment of all 2n labels
-- is counted, including zero labels and selections with empty rows.
def factor {m : ℕ} (ζ : ℂ) (s : ℕ) (k : Fin m) := (ζ ^ ((s : ℤ)-1))^k.val

theorem rawFourierPermanent {n m} {ζ : ℂ} (root : IsPrimitiveRoot ζ m)
    (hm : 1<m) (hn : n<m) (A : Matrix (Fin n) (Fin n) ℂ) :
    (∑ b : Selection n, ∑ u : Fin n → Fin m, ∑ v : Fin n → Fin m,
      monomial A b * (∏ j, factor ζ (b j).card (u j)) *
        ∏ i, factor ζ (row b i).card (v i)) = (m:ℂ)^(2*n) * A.permanent := by
  rw [← filteredPermanent root hm hn A]
  apply Finset.sum_congr rfl
  intro b _
  have expand (s : Fin n → ℕ) :
      (∏ i, filterSum m ζ (s i)) = ∑ u : Fin n → Fin m, ∏ i, factor ζ (s i) (u i) := by
    have one (i : Fin n) : filterSum m ζ (s i) = ∑ k : Fin m, factor ζ (s i) k :=
      (Fin.sum_univ_eq_sum_range (fun k => (ζ ^ ((s i : ℤ)-1))^k) m).symm
    simp_rw [one]
    exact Fintype.prod_sum _
  unfold multiplier
  rw [expand, expand]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

#print axioms rawFourierPermanent
#print axioms filteredPermanent
end
end Frontier.Ising.Filter
