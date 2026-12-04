import Frontier.IsingEmbedding
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Frontier.Ising.Assembly
-- Zero-based rows. Try increasing coordinates from the spectator; otherwise
-- reflect the rectangle about its field row, which is local row one.
def placeRow (N r k i : ℕ) := if k+r ≤ N then k-1+i else k+1-i

theorem anyInterior (N r k : ℕ) (_hr : 2≤r) (room : 2*r+6 ≤ N)
    (interior : 1≤k ∧ k+1<N) :
    placeRow N r k 1 = k ∧
    (∀ i<r, placeRow N r k i < N) ∧
    (∀ i<r, ∀ j<r, placeRow N r k i = placeRow N r k j → i=j) ∧
    (∀ i, i+1<r → placeRow N r k (i+1) = placeRow N r k i+1 ∨
      placeRow N r k i = placeRow N r k (i+1)+1) := by
  by_cases h : k+r ≤ N
  all_goals simp only [placeRow,h,↓reduceIte]
  all_goals refine ⟨by omega, fun i hi => by omega, fun i hi j hj e => by omega, fun i hi => ?_⟩
  · left; omega
  · right; omega

-- The adjustment edge can be placed on row zero, in the first two spare
-- columns. Both its ends are outside the rectangle and off the field row.
theorem adjustmentEdge (N w k : ℕ) (hw : w+3 ≤ N) (hk : 1≤k) :
    0 ≠ k ∧ w < N ∧ w+1 < N ∧ (∀ j<w, j≠w ∧ j≠w+1) := by
  exact ⟨by omega,by omega,by omega,fun j hj => ⟨by omega,by omega⟩⟩

private def siteWeight (h : ℂ) (b : Bool) : ℂ := if b then h else 1

-- Unfold the partition sum over ALL newly added spins. U counts free
-- unfielded spins other than the two endpoints of the adjustable edge.
def paddedSum (U F : ℕ) (h z V : ℂ) :=
  ∑ _ : Fin U → Bool, ∑ f : Fin F → Bool, ∑ a : Bool, ∑ b : Bool,
    V * (∏ j, siteWeight h (f j)) * (if a=b then 1 else z)

theorem paddedValue (U F : ℕ) (h z V : ℂ) :
    paddedSum U F h z V = 2^U * (1+h)^F * (2+2*z) * V := by
  classical
  have fields : (∑ f : Fin F → Bool, ∏ j, siteWeight h (f j)) = (1+h)^F := by
    rw [←Fintype.prod_sum]
    simp [siteWeight,add_comm]
  unfold paddedSum
  simp only [Fintype.sum_bool,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,mul_one]
  have regroup (t : ℂ) : V*t + V*t*z + (V*t*z + V*t) = (V*(2+2*z))*t := by ring
  simp only [regroup,←Finset.mul_sum,fields,Finset.sum_const,Finset.card_univ,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem removeWholeScale (U F : ℕ) (h C P : ℂ) (hC : C ≠ 0) (hm : h ≠ -1) :
    let scale := 2^U * (1+h)^F * 4 * C
    paddedSum U F h (2/scale-1) (C*P) = P := by
  intro scale
  rw [paddedValue]
  have hplus : 1+h ≠ 0 := by intro hz; exact hm (by linear_combination hz)
  dsimp [scale]
  field_simp
  ring

-- Matrix order n, bit length ℓ. A conservative polynomial envelope for the
-- explicit h=2 width formula in the appendix, not a postulate on its size.
def gateWidth (n ℓ : ℕ) :=
  let M := n*n
  let B := M+2*n*ℓ
  let P := 2*M*ℓ
  let S := P*(3*M+2*n*ℓ-3)
  let t := 2*B+7*M+2*n*(ℓ+1)+47*P+16*S
  8*(t+1)+18*P

theorem polynomialWidth {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    gateWidth n ℓ ≤ 3000*(n+1)^5 := by
  have cross := Nat.mul_le_mul_left (2*n) hℓ
  simp only [gateWidth]
  calc
    _ ≤ 8*(2*(n*n+2*n*n)+7*(n*n)+2*n*(n+1)+47*(2*(n*n)*n)+
        16*((2*(n*n)*n)*(3*(n*n)+2*n*n))+1)+18*(2*(n*n)*n) := by
          gcongr; omega
    _ ≤ _ := by nlinarith [Nat.zero_le (n^5),Nat.zero_le (n^4),Nat.zero_le (n^3),
                             Nat.zero_le (n^2)]

theorem compilerWidth (n : ℕ) : gateWidth n n.size ≤ 3000*(n+1)^5 :=
  polynomialWidth (Nat.size_le.mpr Nat.lt_two_pow_self)

#print axioms compilerWidth
#print axioms anyInterior
#print axioms removeWholeScale
end Frontier.Ising.Assembly
