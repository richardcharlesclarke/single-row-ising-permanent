import Frontier.IsingPortDigit
namespace Frontier.Ising.Rectangle
open Frontier.Ising.Port Frontier.Ising.Assembly Finset
noncomputable section

def rowLength (n ℓ : ℕ) := ∑ i : Fin n, ∑ k : Fin ℓ, ∑ j : Fin n,
  (route (address i j) (aux n ℓ i.val k.val)).length
def colLength (n ℓ : ℕ) := ∑ j : Fin n, ∑ k : Fin ℓ, ∑ i : Fin n,
  (route (address i j) (aux n ℓ (n+j.val) k.val)).length
def paperS (n ℓ : ℕ) := 2*(n*n)*ℓ*(3*(n*n)+2*n*ℓ-3)

theorem routeLengthQ {p q : ℕ} (hq : 0<q) :
    ((route p q).length : ℚ) = 2*p+2*q-1 := by
  have dl (lo k : ℕ) : (down lo k).length=k := by induction k with
    | zero => rfl
    | succ k ih => simp [down,ih]
  simp only [route,List.length_append,dl,lead]
  have bound : 2≤1+2*q := by omega
  push_cast [Nat.cast_sub bound,show 1+2*p-1=2*p by omega]; ring

private theorem sumIndex (n : ℕ) : (∑ (i : Fin n), (i.val:ℚ)) = n*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]; ring

theorem swapCount {n ℓ : ℕ} (hn : 0<n) : rowLength n ℓ + colLength n ℓ = paperS n ℓ := by
  have pos (l k : ℕ) : 0<aux n ℓ l k := by unfold aux; positivity
  have sub : 3 ≤ 3*(n*n)+2*n*ℓ := by nlinarith [Nat.one_le_iff_ne_zero.mpr hn.ne']
  apply Nat.cast_injective (R:=ℚ)
  push_cast [rowLength,colLength,paperS,Nat.cast_sub sub]
  simp_rw [routeLengthQ (pos _ _)]
  simp only [address,aux,Nat.cast_add,Nat.cast_mul]
  simp only [mul_add,add_mul,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,←mul_sum,←sum_mul,sumIndex]
  ring

def special (n : ℕ) (k : Fin n.size) := (digitPhase n k)^(-2:ℤ)
theorem specialIff (n : ℕ) (k : Fin n.size) :
    special n k = -1 ↔ k.val+1=n.size := by
  have root : IsPrimitiveRoot (compilerRoot n) (2*2^n.size) := Complex.isPrimitiveRoot_exp _ (by positivity)
  have nz := (digitAllowed n k).1
  have key : special n k = -1 ↔ (digitPhase n k)^2 = -1 := by
    unfold special
    rw [show (-2:ℤ) = -((2:ℕ):ℤ) by norm_num,zpow_neg,zpow_natCast]
    constructor
    · intro he; have := congrArg Inv.inv he; simpa using this
    · intro he; simp [he]
  rw [key]
  constructor
  · intro he
    by_contra wrong
    have lt : k.val+1<n.size := by have := k.isLt; omega
    have p := Nat.pow_lt_pow_right (a:=2) (by decide) lt
    rw [pow_succ] at p
    apply root.pow_ne_one_of_pos_of_lt (l:=2^k.val*2*2) (by positivity) (by omega)
    rw [pow_mul,pow_mul]
    change ((digitPhase n k)^2)^2=1
    rw [he]; norm_num
  · intro e
    have prim : IsPrimitiveRoot ((compilerRoot n)^(2^n.size)) 2 :=
      root.pow (by positivity) (Nat.mul_comm ..)
    rw [digitPhase,←pow_mul,←pow_succ,e,prim.eq_neg_one_of_two_right]

end
end Frontier.Ising.Rectangle
