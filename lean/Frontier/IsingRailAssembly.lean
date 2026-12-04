import Frontier.IsingPorts

/-! Zero-based physical rows, following Grid.pair_parity. A signed basis
configuration stores all rail values and the sign of its coefficient. -/
namespace Frontier.Ising.Assembly
@[ext] structure State where
  bits : ℕ → Bool
  negative : Bool

def swapAt (i : ℕ) (v : State) : State :=
  ⟨fun j => if j=i then v.bits (i+1) else if j=i+1 then v.bits i else v.bits j,
   xor v.negative (v.bits i && v.bits (i+1))⟩

private theorem involution (i : ℕ) (v : State) : swapAt i (swapAt i v) = v := by
  cases v with | mk bits sign =>
    apply State.ext
    · funext j; by_cases h : j=i <;> by_cases hh : j=i+1 <;> simp [swapAt,h,hh]
    · simp only [swapAt,ite_true,Nat.add_one_ne_self,ite_false]
      cases sign <;> cases bits i <;> cases bits (i+1) <;> rfl

def run (swaps : List ℕ) (v : State) := swaps.foldl (fun s i => swapAt i s) v

theorem undo (xs : List ℕ) (v : State) : run xs.reverse (run xs v) = v := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih =>
    change run (i::xs).reverse (run xs (swapAt i v)) = v
    simp only [List.reverse_cons,run,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (congrArg (swapAt i) (ih (swapAt i v))).trans (involution i v)

-- [lo+k-1, ..., lo] transcribes range(lo+k-1,lo-1,-1).
def down (lo : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => (lo+k)::down lo k

private theorem arrives (lo k : ℕ) (v : State) :
    (run (down lo k) v).bits lo = v.bits (lo+k) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    change (run (down lo k) (swapAt (lo+k) v)).bits lo = _
    rw [ih]; simp [swapAt,Nat.add_assoc]

private theorem untouched (lo k j : ℕ) (v : State) (h : j<lo ∨ lo+k<j) :
    (run (down lo k) v).bits j = v.bits j := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    change (run (down lo k) (swapAt (lo+k) v)).bits j = _
    rw [ih _ (by omega)]
    simp [swapAt,show j ≠ lo+k by omega,show j ≠ lo+k+1 by omega]

def lead (p : ℕ) := 1+2*p
def route (p q : ℕ) := down 1 (lead p-1) ++ down 2 (lead q-2)

theorem ports (p q : ℕ) (hpq : p<q) (v : State) :
    (run (route p q) v).bits 1 = v.bits (lead p) ∧
    (run (route p q) v).bits 2 = v.bits (lead q) ∧
    (run (route p q) v).bits 0 = v.bits 0 := by
  let a := lead p
  let b := lead q
  have ha : 1+(a-1)=a := by dsimp [a,lead]; omega
  have hb : 2+(b-2)=b := by dsimp [b,lead]; omega
  have hab : a<b := by dsimp [a,b,lead]; omega
  simp only [route,run,List.foldl_append]
  change (run (down 2 (b-2)) (run (down 1 (a-1)) v)).bits 1 = v.bits a ∧
         (run (down 2 (b-2)) (run (down 1 (a-1)) v)).bits 2 = v.bits b ∧
         (run (down 2 (b-2)) (run (down 1 (a-1)) v)).bits 0 = v.bits 0
  rw [untouched 2 _ 1 _ (Or.inl (by decide)),arrives 1,ha,arrives 2,hb,
      untouched 1 _ b _ (Or.inr (by omega)),untouched 2 _ 0 _ (Or.inl (by decide)),
      untouched 1 _ 0 _ (Or.inl (by decide))]
  exact ⟨rfl,rfl,rfl⟩

-- A diagonal operation can be arbitrary, including zero on some inputs.
-- The state tracks the accumulated minus signs as well as all the spin bits.
def roundTrip (p q : ℕ) (gate : Bool → Bool → ℂ) (v : State) :=
  let atPorts := run (route p q) v
  (gate (atPorts.bits 1) (atPorts.bits 2), run (route p q).reverse atPorts)

theorem routedGate (p q : ℕ) (hpq : p<q) (gate : Bool → Bool → ℂ) (v : State) :
    roundTrip p q gate v = (gate (v.bits (lead p)) (v.bits (lead q)),v) := by
  simp [roundTrip,(ports p q hpq v).1,(ports p q hpq v).2.1,undo]

private theorem down_bounds {lo k j : ℕ} (hj : j ∈ down lo k) : lo ≤ j ∧ j < lo+k := by
  induction k with
  | zero => simp [down] at hj
  | succ k ih =>
    simp only [down,List.mem_cons] at hj
    rcases hj with rfl|h
    · omega
    · have := ih h; omega

theorem safeSwaps {B p q j : ℕ} (hpq : p<q) (hq : q<B) (hj : j ∈ route p q) :
    1 ≤ j ∧ j+1 < 1+2*B := by
  simp only [route,List.mem_append] at hj
  rcases hj with h|h <;> have bound := down_bounds h <;> simp [lead] at bound <;> omega

-- A plausible Python off-by-one: stop the second descent at row 3.
-- The valid encoded input (00)(11) sends zero to the second port.
theorem omittedSwapFails :
    let v : State := ⟨fun j => decide (j=3 ∨ j=4),false⟩
    (run (down 1 (lead 0-1) ++ down 3 (lead 1-3)) v).bits 2 ≠ v.bits (lead 1) := by decide

#print axioms routedGate
#print axioms safeSwaps
end Frontier.Ising.Assembly
