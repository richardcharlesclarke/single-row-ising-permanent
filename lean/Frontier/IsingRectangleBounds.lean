import Frontier.IsingRectangleSchedule
namespace Frontier.Ising.Rectangle
open Frontier.Ising.Assembly Frontier.Ising.Port
noncomputable section
def fits (h : ℕ) : C → Prop
  | .idle => True
  | .H r _ => r<h
  | .V r _ => r+1<h
abbrev bounded (h : ℕ) (xs : List C) := ∀ c ∈ xs, fits h c

theorem appendFits {h xs ys} (a : bounded h xs) (b : bounded h ys) : bounded h (xs++ys) := by
  intro c hc; rcases List.mem_append.mp hc with e|e
  · exact a _ e
  · exact b _ e
theorem flatFits {α h} {xs : List α} {f : α → List C} (good : ∀ a ∈ xs, bounded h (f a)) :
    bounded h (xs.flatMap f) := by
  intro c hc; obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hc; exact good _ ha _ he

theorem packetFits {h c} (hh : 1<h) (hc : fits h c) : bounded h (packet c) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hm
  · exact hc
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm; exact hh
theorem twoFits {h r} (hh : 1<h) (hr : r+1<h) (es : List E) : bounded h (twoCols r es) := by
  apply flatFits; intro e _; apply packetFits hh
  cases e <;> dsimp only [lifted,fits] <;> omega

theorem routeFits {p q b} (hp : p<q) (hq : q<b) (η : ℂ) : bounded (1+2*b) (routedCols η p q) := by
  have hh : 2<1+2*b := by omega
  have path (xs : List ℕ) (good : ∀ j ∈ xs, j+1<1+2*b) : bounded (1+2*b) (swapPath xs) := by
    apply flatFits; intro r hr; exact twoFits (by omega) (good _ hr) _
  have safe := fun r (hr : r∈route p q) => (safeSwaps hp hq hr).2
  apply appendFits _ (path _ (fun j hj => safe j (by simpa using hj)))
  apply appendFits
  · apply appendFits _ (path _ safe)
    apply appendFits <;> apply packetFits (by omega) <;> dsimp only [fits,lead] <;> omega
  · intro c hc
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
    cases a with
    | idle => trivial
    | hor r z => cases r <;> dsimp [portLift,fits] <;> omega
    | ver r z => cases r <;> dsimp [portLift,fits] <;> omega

private theorem groupFits {xs h} (good : ∀ x ∈ xs, bounded h x.cols) :
    bounded h (group xs).cols := flatFits good
private theorem batchFits {n h} (f : Fin n → Segment) (good : ∀ i, bounded h (f i).cols) :
    bounded h (batch f).cols := by
  apply groupFits; intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact good i

theorem rectangleFits {n} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) : bounded (height n) (emitted A) := by
  have hb : 0<count n := by unfold count; positivity
  have hh : 1<height n := by unfold height; omega
  have home {q} (hq : q<count n) : lead q+1<height n := by unfold lead height; omega
  have ends : bounded (height n) (endCols (count n)) := by
    apply flatFits; intro r hr; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact packetFits hh (home i.isLt)
  have lines (l : Fin (2*n)) (es : Fin n → Fin n × Fin n) : bounded (height n) (line n l es).cols := by
    apply batchFits; intro k
    have auxb := auxLayout (n:=n) (ℓ:=n.size) l.isLt k.isLt
    apply groupFits; intro g hg; simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact twoFits hh (home auxb.2.1) _
    · apply batchFits; intro i
      exact routeFits (lt_of_lt_of_le (rowMajor _ _).2.2 auxb.1) auxb.2.1 _
  apply appendFits _ ends
  apply appendFits (appendFits (packetFits hh (by trivial)) ends)
  apply groupFits; intro g hg; simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl
  · apply batchFits; intro i; apply batchFits; intro j
    have h := (rowMajor i j).2.2
    apply twoFits hh (home (by unfold count; omega))
  · apply batchFits; intro i; exact lines (rowId i) _ 
  · apply batchFits; intro j; exact lines (colId j) _
end
end Frontier.Ising.Rectangle
