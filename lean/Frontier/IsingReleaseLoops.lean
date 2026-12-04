import Frontier.IsingReleaseSource
namespace Frontier.Ising.Release
open Frontier.Ising.Assembly Frontier.Ising.Rectangle
noncomputable section

theorem rangeFin (m : ℕ) : List.range m = List.ofFn (fun j : Fin m => j.val) := by
  apply List.ext_getElem <;> simp

theorem strideFin (a m d : ℕ) : List.range' a m d =
    List.ofFn (fun j : Fin m => a+d*j.val) := by
  apply List.ext_getElem <;> simp

theorem splitRanges (n : ℕ) : List.range (2*n) =
    List.ofFn (fun i : Fin n => i.val) ++ List.ofFn (fun j : Fin n => n+j.val) := by
  rw [two_mul,List.range_add,rangeFin]; simp [List.map_ofFn,Function.comp_def]

abbrev selected := sourceEntries

theorem rowSelected {n} (i : Fin n) :
    selected n i = List.ofFn (fun j : Fin n => address i j) := by
  simp [selected,sourceEntries,i.isLt,up,Nat.add_mul,strideFin,address]

theorem colSelected {n} (j : Fin n) :
    selected n (n+j.val) = List.ofFn (fun i : Fin n => address i j) := by
  have hn : 0<n := Nat.zero_lt_of_lt j.isLt
  have big : j.val ≤ n*n := by nlinarith [j.isLt,Nat.mul_le_mul_right n (show 1≤n by omega)]
  have sz : (n*n-j.val+n-1)/n=n := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul,one_mul]; omega
  have idx : ¬ n+j.val<n := by omega
  simp only [selected,sourceEntries,ite_eq_right idx,Nat.add_sub_cancel_left,stride,sz,strideFin,address]
  congr 1; funext i; ring

theorem endsRange (b : ℕ) : stride 1 (pyHeight b-1) 2 = pairs b := by
  have cnt : (pyHeight b-1-1+2-1)/2=b := by unfold pyHeight; omega
  rw [stride,cnt,strideFin]; rfl

theorem entryIndices (n : ℕ) (val : ℕ → ℂ) :
    ((List.range (n*n)).map val).zipIdx =
      (List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin n =>
        (val (address i j),address i j)))).flatten := by
  have enumerate (m : ℕ) : ((List.range m).map val).zipIdx =
      List.ofFn (fun i : Fin m => (val i.val,i.val)) := by
    apply List.ext_getElem <;> simp
  rw [enumerate,List.ofFn_mul]; rfl

theorem eachCols {m} (f : Fin m → Segment) :
    (batch f).cols = (List.ofFn (fun i => (f i).cols)).flatten := by
  simp [batch,group,List.flatMap_def,List.map_ofFn,Function.comp_def]

end
end Frontier.Ising.Release
