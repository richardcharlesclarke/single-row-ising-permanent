import Frontier.IsingPortTransfer
namespace Frontier.Ising.Port
open Finset
noncomputable section

private def horizontal (b : Bond) (r : Row) (x y : Bool) : ℂ :=
  if x=y then 1 else match b with
    | .hor j z => if j=r then z else 0
    | _ => 0
private def vertical (b : Bond) (s : Spin) : ℂ :=
  match b with
  | .ver r z => if different r s then z else 1
  | _ => 1

-- The incoming and arriving physical spins are independent summation
-- indices. Unspecified horizontal bonds copy, unspecified vertical bonds
-- are neutral; the field occurs once on the middle active row.
def physicalColumn {m : ℕ} (b : Bond) (v : (Fin m → Bool) → Wave)
    (y : Fin m → Bool) (s : Spin) : ℂ :=
  (if s.2.1 then 2 else 1)*vertical b s*
    ∑ x : Fin m → Bool, (∏ j, if x j=y j then (1:ℂ) else 0) *
      ∑ a : Bool, ∑ d : Bool, ∑ e : Bool,
        horizontal b .top a s.1 * horizontal b .mid d s.2.1 *
          horizontal b .bot e s.2.2 * v x (a,d,e)

theorem columnOnAllRows {m : ℕ} (b : Bond) (v : (Fin m → Bool) → Wave) (y : Fin m → Bool) :
    physicalColumn b v y = column b (v y) := by
  funext ⟨a,d,e⟩
  simp only [physicalColumn,Attack.productOfIdleBonds,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  cases b with
  | idle => cases a <;> cases d <;> cases e <;> simp [column,bare,horizontal,vertical ]
  | hor r z =>
    cases r <;> cases a <;> cases d <;> cases e <;>
      simp [column,bare,horizontal,vertical,flip ] <;> ring
  | ver r z =>
    cases r <;> cases a <;> cases d <;> cases e <;>
      simp [column,bare,horizontal,vertical,different ] <;> ring

def physicalRun {m : ℕ} (bs : List Bond) (v : (Fin m → Bool) → Wave) :=
  bs.foldl (fun w b => physicalColumn b w) v

theorem physicalRestriction {m : ℕ} (bs : List Bond) (v : (Fin m → Bool) → Wave)
    (y : Fin m → Bool) : physicalRun bs v y = raw bs (v y) := by
  induction bs generalizing v with
  | nil => rfl
  | cons b bs ih =>
    change physicalRun bs (physicalColumn b v) y = raw bs (column b (v y))
    rw [ih,columnOnAllRows]

theorem rawLinear (bs : List Bond) (a b : ℂ) (u v : Wave) :
    raw bs (fun s => a*u s+b*v s) = fun s => a*raw bs u s+b*raw bs v s := by
  induction bs generalizing u v with
  | nil => rfl
  | cons f fs ih =>
    change raw fs (column f _) = _
    have h : column f (fun s => a*u s+b*v s) = fun s => a*column f u s + b*column f v s := by
      funext s; cases f <;> dsimp only [column,bare] <;> ring
    rw [h,ih]; rfl

theorem rawScale (bs : List Bond) (a : ℂ) (u : Wave) :
    raw bs (fun s => a*u s) = fun s => a*raw bs u s := by
  simpa using rawLinear bs a 0 u u

theorem rawSum {ι : Type} (bs : List Bond) (f : ι → Wave) (xs : Finset ι) :
    raw bs (fun s => ∑ i ∈ xs, f i s) = fun s => ∑ i ∈ xs, raw bs (f i) s := by
  classical
  induction xs using Finset.induction_on with
  | empty => simpa using rawScale bs 0 (fun _ => 0)
  | insert x xs hx ih =>
    simp only [sum_insert hx]
    simpa [ih] using rawLinear bs 1 1 (f x) (fun s => ∑ i ∈ xs, f i s)
end
end Frontier.Ising.Port
