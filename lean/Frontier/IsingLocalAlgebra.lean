import Frontier.IsingLocalMethods
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Frontier.Ising.Local
open Complex
noncomputable section

theorem joinAssoc (x y z : Result) : joinResult (joinResult x y) z = joinResult x (joinResult y z) := by
  cases x <;> cases y <;> cases z <;> simp [joinResult,List.append_assoc]
theorem runAppend (xs ys : List Raw) : run (xs++ys) = joinResult (run xs) (run ys) := by
  induction xs with
  | nil => cases h : run ys <;> simp [run,joinResult,h]
  | cons x xs ih => simp only [List.cons_append,run,ih,joinAssoc]

-- Exact closed complex arithmetic. Normalization of all fixed coefficients
-- is done with these rational-pair operations inside Lean.
def g (a b : ℚ) : ℂ := ⟨a,b⟩
private theorem gAdd (a b c d : ℚ) : g a b + g c d = g (a+c) (b+d) := by
  apply Complex.ext <;> simp [g]
private theorem gSub (a b c d : ℚ) : g a b - g c d = g (a-c) (b-d) := by
  apply Complex.ext <;> simp [g]
private theorem gNeg (a b : ℚ) : -g a b = g (-a) (-b) := by apply Complex.ext <;> simp [g]
private theorem gMul (a b c d : ℚ) : g a b * g c d = g (a*c-b*d) (a*d+b*c) := by
  apply Complex.ext <;> simp [g,Complex.mul_re,Complex.mul_im]
private theorem gDiv (a b c d : ℚ) : g a b / g c d =
    g ((a*c+b*d)/(c*c+d*d)) ((b*c-a*d)/(c*c+d*d)) := by
  apply Complex.ext <;> simp [g,Complex.div_re,Complex.div_im,Complex.normSq_apply] <;> ring
private theorem gZero (a b : ℚ) : g a b = g 0 0 ↔ a=0 ∧ b=0 := by
  rw [Complex.ext_iff]; simp [g]
private theorem z0 : (0:ℂ) = g 0 0 := rfl
private theorem z1 : (1:ℂ) = g 1 0 := by apply Complex.ext <;> simp [g]
private theorem zI : Complex.I = g 0 1 := rfl
private theorem zNum (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℂ) = g n 0 := by
  apply Complex.ext <;> simp [g]; rfl
local macro "fixed_word" : tactic => `(tactic|
  (simp only [run,normalize,horizontal,reqH,reqV,occ,List.append_nil,List.nil_append,
    List.cons_append,List.append_assoc,List.flatMap_cons,List.flatMap_nil,List.foldr,
    z0,z1,zNum,zI,gAdd,gSub,gMul,gDiv,gNeg,gZero]
   <;> norm_num [joinResult]))

def H (r : ℕ) (a b : ℚ) : Mark := some (.h r (g a b))
def V (r : ℕ) (a b : ℚ) : Mark := some (.v r (g a b))
def rowHadWord : List Mark := [H 1 2 0,none,H 1 3 0,none,H 1 (-5/4) 0,none,H 1 (5/11) 0]

theorem hadWord (r : ℕ) : run (logicalHad r) = .ok [H r 0 1,V r 0 (-1),H r 0 1] := by
  unfold logicalHad H V
  fixed_word
theorem swapWord (r : ℕ) : run (swap r) =
    .ok [H r 0 1,H (r+1) 0 1,V r 0 (-1),H r 0 (-1),H (r+1) 0 (-1),V r 0 (-1),H r 0 1,H (r+1) 0 1] := by
  unfold swap H V
  fixed_word
theorem rowHadExact : run rowHad = .ok rowHadWord := by
  unfold rowHad rowHadWord H
  fixed_word

theorem variableEdge (r : ℕ) (x : ℂ) : run (reqV r 1 x) = .ok [some (.v r x)] := by
  simp [reqV,run,normalize,joinResult]
theorem entryWord (r : ℕ) (x : ℂ) : run (entry r x true) =
    .ok ([H r 0 1,V r 0 (-1),H r 0 1] ++ [some (.v r x)] ++ [H r 0 1,V r 0 (-1),H r 0 1]) := by
  simp [entry,runAppend,hadWord,variableEdge,joinResult]

theorem entryOff (r : ℕ) (x : ℂ) : run (entry r x false) =
    .ok ([V r (-1) 0,H r 0 1,V r 0 (-1),H r 0 1] ++ [some (.v r x)] ++
      [H r 0 1,V r 0 (-1),H r 0 1,V r (-1) 0]) := by
  have flip : run (reqV r 1 (-1)) = .ok [V r (-1) 0] := by unfold V; fixed_word
  simp [entry,runAppend,hadWord,flip,variableEdge,joinResult]

def turnWord (kind : Kind) (back : Bool) : List Mark :=
  let sign : ℚ := if back then -1 else 1
  if kind.isX then [H (kind.index-1) 0 sign]
  else if kind.isZ2 then rowHadWord ++ [H 1 0 sign] ++ rowHadWord
  else [V (kind.index-1) 0 (-sign)]

theorem spinExact (kind : Kind) (back : Bool) :
    run (spin kind (if back then 1/2 else 1) (if back then -I*(1/2) else I)) =
      .ok (turnWord kind back) := by
  cases back <;> by_cases hx : kind.isX <;> by_cases hz : kind.isZ2 <;>
    simp only [spin,turnWord,hx,hz,Bool.false_eq_true,ite_true,ite_false,rowSpin,rowHad,
      rowHadWord,H,V] <;> fixed_word

def weights (r : ℕ) (a b : ℂ) : Result :=
  if a+b=0 then (if a-b=0 then .error .zeroHorizontal else .ok [H r 0 1,H r 0 1])
  else .ok [some (.h r ((a-b)/(a+b)))]

private theorem halveZero (a : ℂ) : a*(1/2)=0 ↔ a=0 := by simp
theorem occExact (r : ℕ) (a b : ℂ) : run (occ r a b) = weights r a b := by
  have c : ((a-b)*(1/2:ℂ))/((a+b)*(1/2))=(a-b)/(a+b) := by
    rw [mul_div_mul_right _ _ (by norm_num : (1/2:ℂ)≠0)]
  by_cases h : a+b=0 <;> by_cases j : a-b=0 <;>
    simp only [occ,reqH,List.append_nil,run,normalize,horizontal,halveZero,h,j,ite_true,
      ite_false,c,weights,joinResult,List.append_nil,H,zI,zero_mul,zero_div]

private theorem halfWeights (r : ℕ) (a b : ℂ) : weights r (a*(1/2)) (b*(1/2)) = weights r a b := by
  unfold weights
  simp only [←add_mul,←sub_mul,halveZero,mul_div_mul_right _ _ (by norm_num : (1/2:ℂ)≠0)]

theorem rowSpinExact (a b : ℂ) : run (rowSpin a b) =
    joinResult (.ok rowHadWord) (joinResult (weights 1 a b) (.ok rowHadWord)) := by
  simp only [rowSpin,List.append_nil,runAppend,rowHadExact,occExact,halfWeights]

theorem turns (ks : List Kind) (back : Bool) :
    run (ks.flatMap (fun kind => spin kind (if back then 1/2 else 1) (if back then -I*(1/2) else I) ++ [])) =
    .ok (ks.flatMap (fun kind => turnWord kind back)) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons,runAppend,List.append_nil] at *
    rw [spinExact,ih]; rfl

def preWord := rotations.reverse.flatMap (fun k => turnWord k true) ++ rowHadWord
def postWord := rowHadWord ++ rotations.flatMap (fun k => turnWord k false)

theorem portsExact (a b : ℂ) : run (ports a b) =
    joinResult (.ok preWord) (joinResult (weights 1 a b) (.ok postWord)) := by
  have back := turns rotations.reverse true
  have front := turns rotations false
  simp only [ite_true,Bool.false_eq_true,ite_false,List.append_nil] at back front
  simp only [ports,List.append_nil,runAppend,back,front,rowSpinExact,preWord,postWord]
  cases weights 1 a b <;> simp [joinResult,List.append_assoc]

end
end Frontier.Ising.Local
