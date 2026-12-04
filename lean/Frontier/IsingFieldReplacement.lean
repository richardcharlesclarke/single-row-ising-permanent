import Frontier.IsingSquarePadding

namespace Frontier.Ising.FieldReplacement
open Frontier.Ising.Attack Frontier.Ising.Rectangle Frontier.Ising.Assembly
noncomputable section

-- Apply a two-spin-channel matrix on the field wire, fixing every other
-- spin. The incoming wave may correlate the field spin with any other row.
def onWire (m : M) (u : Amp) (s : Config) : ℂ :=
  if s 1 then m.bl*u (toggle 1 s)+m.br*u s
  else m.tl*u s+m.tr*u (toggle 1 s)

private theorem compose (a b : M) (u : Amp) :
    onWire a (onWire b u) = onWire (mul a b) u := by
  funext s; cases hs : s 1 <;> simp [onWire,mul,hs] <;> ring

private theorem fieldColumn (h z : ℂ) (u : Amp) :
    physAt h (.H 1 z) u = onWire (column h z) u := by
  funext s; cases hs : s 1 <;> simp [physAt,base,onWire,column,field,bond,mul,diag,hs]; ring

-- 'word' lists matrix factors left to right; the physical columns arrive
-- in the reverse order. All extra horizontal bonds lie on the field row.
def suffix (zs : List ℂ) : List C := zs.reverse.map (.H 1)
private theorem suffixRun (h : ℂ) (zs : List ℂ) (u : Amp) :
    runAt h (suffix zs) u = onWire (word h zs) u := by
  induction zs with
  | nil => funext s; cases hs : s 1 <;> simp [suffix,runAt,Attack.word,ident,onWire,diag,hs]
  | cons z zs ih =>
    change runAt h (suffix (z::zs)) u = onWire (mul (column h z) (word h zs)) u
    have split : suffix (z::zs) = suffix zs ++ [.H 1 z] := by simp [suffix]
    rw [split,show runAt h (suffix zs ++ [.H 1 z]) u =
      physAt h (.H 1 z) (runAt h (suffix zs) u) from List.foldl_append,ih,fieldColumn,compose]

structure Correction (h : ℂ) where
  weights : List ℂ
  scale : ℂ
  nonzero : scale ≠ 0
  action : word h weights = sm scale (diag 1 (2/h))

theorem existsCorrection (h : ℂ) (h0 : h≠0) (h1 : h≠1) (hm : h≠ -1) :
    Nonempty (Correction h) := by
  obtain ⟨zs,k,hk,e⟩ := fieldCorrection h (2/h) h0 h1 hm
  exact ⟨⟨zs,k,hk,e⟩⟩

def expand {h} (p : Correction h) (cs : List C) := cs.flatMap (fun c => c::suffix p.weights)
private theorem oneColumn {h} (p : Correction h) (h0 : h≠0) (c : C) (u : Amp) :
    runAt h (c::suffix p.weights) u = fun s => p.scale*phys c u s := by
  change runAt h (suffix p.weights) (physAt h c u) = _
  rw [suffixRun,p.action]
  funext s
  cases hs : s 1 <;> simp [onWire,sm,diag,physAt,phys,hs]; field_simp

theorem expandRun {h} (p : Correction h) (h0 : h≠0) (cs : List C) (u : Amp) :
    runAt h (expand p cs) u = fun s => p.scale^cs.length * runCols cs u s := by
  induction cs generalizing u with
  | nil => simp [expand,runAt,runCols]
  | cons c cs ih =>
    change runAt h ((c::suffix p.weights) ++ expand p cs) u = _
    rw [show runAt h ((c::suffix p.weights) ++ expand p cs) u =
      runAt h (expand p cs) (runAt h (c::suffix p.weights) u) from List.foldl_append,
      oneColumn p h0,ih,runScale]
    funext s; simp [runCols,pow_succ]; ring

private theorem expandedFits {h r} (p : Correction h) (hr : 1<r) (cs : List C)
    (ok : bounded r cs) : bounded r (expand p cs) := by
  apply flatFits
  intro c hc b hb
  rcases List.mem_cons.mp hb with rfl|bmem
  · exact ok _ hc
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp bmem
    exact hr

theorem expandedWidth {h} (p : Correction h) (cs : List C) :
    (expand p cs).length = cs.length*(1+p.weights.length) := by
  induction cs with
  | nil => simp [expand]
  | cons c cs ih =>
    change ((c::suffix p.weights) ++ expand p cs).length = _
    simp [suffix,ih]; ring

-- Replace the columns of the proven h=2 rectangle; its first column has
-- no incoming bond, so its replacement starts with the same field-only site.
def grid {h n} (p : Correction h) (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) : Padding.Grid :=
  let cs := (expand p (emitted A)).tail
  ⟨2*count n,cs.length,fieldRow hn,Fin.cons (fun _ => 1) (fun i j => vbond (cs.get i) j.val),
    fun i j => hbond (cs.get i) j.val⟩

private theorem first {h n} (p : Correction h) (A : Matrix (Fin n) (Fin n) ℂ) :
    C.idle::(expand p (emitted A)).tail = expand p (emitted A) := rfl

def coefficient {h} (p : Correction h) (n : ℕ) := p.scale^(gateWidth n n.size)*manuscriptScale n
theorem rectangle {h n} (p : Correction h) (h0 : h≠0) (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (grid p hn A).Z h = coefficient p n * A.permanent := by
  have rows : 2*count n+1=height n := by unfold height; omega
  have pos : 1<height n := by have hb : 0<count n := by unfold count; positivity
                              unfold height; omega
  have ok := expandedFits p pos (emitted A) (rectangleFits hn A)
  have boundedTail : bounded (2*count n+1) (expand p (emitted A)).tail := by
    rw [rows]; intro c hc
    apply ok
    rw [←first p A]; exact List.mem_cons_of_mem _ hc
  rw [Padding.freeSum]
  change literalAt h (fieldRow hn) (expand p (emitted A)).tail = _
  rw [literalTransferAt h _ rfl _ boundedTail,first,expandRun p h0]
  have original : physSum (2*count n+1) (runCols (emitted A) (fun _ => 1)) =
      manuscriptScale n * A.permanent := by
    have bound : bounded (2*count n+1) (emitted A).tail := by
      rw [rows]; intro c hc; apply rectangleFits hn A
      exact List.mem_cons_of_mem _ hc
    exact (literalTransfer _ rfl _ bound).symm.trans (spinRectanglePermanent hn A)
  unfold physSum
  rw [←Finset.mul_sum]
  change p.scale^(emitted A).length * physSum _ _ = _
  rw [original,emittedWidth hn]; unfold coefficient; ring

theorem gridWidth {h n} (p : Correction h) (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (grid p hn A).cols+1 = gateWidth n n.size*(1+p.weights.length) := by
  have len := congrArg List.length (first p A)
  exact len.trans ((expandedWidth p _).trans (by rw [emittedWidth hn]))

-- The padding weight is fixed before the matrix entries are supplied.
def squareScale {h} (p : Correction h) (n N : ℕ) : ℂ :=
  let w := gateWidth n n.size*(1+p.weights.length)
  2^(N*N-(2*count n+1)*w-(N-w)) * (1+h)^(N-w) * coefficient p n

theorem squarePermanent {h n N k} (p : Correction h) (h0 : h≠0) (hm : h≠ -1)
    (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ)
    (room : (3000*(n+1)^5+3)*(1+p.weights.length) ≤ N)
    (interior : 1≤k ∧ k+2≤N) :
    let S := Padding.square (grid p hn A) N k (2/squareScale p n N-1)
    S.rows+1=N ∧ S.cols+1=N ∧ S.field.val=k ∧ S.Z h=A.permanent := by
  have w := gridWidth p hn A
  let d := 1+p.weights.length
  have base : Padding.side n*d ≤ N := (Nat.mul_le_mul_right d (Padding.sideBound n)).trans room
  have orig : Padding.side n ≤ N := (Nat.le_mul_of_pos_right _ (by dsimp [d]; omega)).trans base
  have wroom := (Nat.mul_le_mul_right d (Nat.le_max_left _ _ :
      gateWidth n n.size+3 ≤ Padding.side n)).trans base
  have fit : Padding.Fits (grid p hn A) N k := by
    refine ⟨rfl,interior.1,interior.2,(Nat.le_max_right _ _).trans orig,?_⟩
    rw [w]; rw [Nat.add_mul] at wroom
    dsimp [d] at wroom; omega
  have c : Padding.correction (grid p hn A) N h (coefficient p n) = 2/squareScale p n N-1 := by
    unfold Padding.correction Padding.padFactor squareScale
    rw [w]; rfl
  obtain ⟨r,l,f⟩ := Padding.squareGeometry fit (2/squareScale p n N-1)
  refine ⟨r,l,f,?_⟩
  rw [←c]
  exact Padding.removeScale fit h _ _ (by intro bad; exact hm (by linear_combination bad))
    (mul_ne_zero (pow_ne_zero _ p.nonzero) (scaleNonzero _)) (rectangle p h0 hn A)

-- At h=-2 the required occupation ratio is -1. A single normalized
-- edge has eigenvalues 1+z and 1-z, which can never be opposites.
theorem minusTwoControl : (2/(-2):ℂ) = -1 ∧
    (¬ ∃ z k : ℂ, 1+z=k ∧ 1-z= -k) ∧ Nonempty (Correction (-2)) := by
  refine ⟨by norm_num,?_,existsCorrection _ (by norm_num) (by norm_num) (by norm_num)⟩
  rintro ⟨z,k,h₁,h₂⟩
  have bad : (2:ℂ)=0 := by linear_combination h₁+h₂
  norm_num at bad

-- Independently test the manuscript's occupation-basis word, with its
-- printed left and right rescalings, for every root of its quadratic.
theorem appendixHadamard (s c u : ℂ) (hs : s≠0) (hc : c≠0) (hc2 : 1-c^2≠0)
    (root : 2*c^2*(1+u)^2+(1-c^2)^2*u=0) :
    let A := 1+c^2*u
    let B := c*(1+u)
    let D := c^2+u
    let Do := sm s (bond c)
    u≠0 ∧ u≠ -1 ∧ A≠0 ∧ B≠0 ∧ D≠0 ∧
      mul (mul (sm (1/s^2) (diag (1/A) (1/B))) (mul (mul Do (diag 1 u)) Do))
        (diag 1 (A/B)) = H := by
  dsimp only
  let A := 1+c^2*u
  let B := c*(1+u)
  let D := c^2+u
  have hu : u≠ -1 := by intro e; rw [e] at root; apply pow_ne_zero 2 hc2; linear_combination -root
  have hB : B≠0 := mul_ne_zero hc (by intro e; exact hu (by linear_combination e))
  have e : A*D = -B^2 := by dsimp [A,B,D]; linear_combination root
  have hA : A≠0 := by intro ha; rw [ha,zero_mul] at e; exact pow_ne_zero 2 hB (by linear_combination e)
  have hD : D≠0 := by intro hd; rw [hd,mul_zero] at e; exact pow_ne_zero 2 hB (by linear_combination e)
  have hu0 : u≠0 := by
    intro hz; rw [hz] at root; apply pow_ne_zero 2 hc; linear_combination root / 2
  refine ⟨hu0,hu,hA,hB,hD,?_⟩
  have mid : mul (mul (sm s (bond c)) (diag 1 u)) (sm s (bond c)) = sm (s^2) ⟨A,B,B,D⟩ := by
    ext <;> simp [A,B,D,sm,mul,bond,diag] <;> ring
  change mul (mul (sm (1/s^2) (diag (1/A) (1/B))) _) (diag 1 (A/B)) = H
  rw [mid]
  ext <;> simp [mul,diag,sm,H] <;> field_simp
  linear_combination e

-- In the appendix itself, the permitted choice h=i, u=-i has A/B=-1.
-- Both diagonal rescalings in the displayed Hadamard word hit this branch.
theorem appendixRatioFault :
    let h := Complex.I
    let c := (1-h)/(1+h)
    let u := -Complex.I
    let A := 1+c^2*u
    let B := c*(1+u)
    c = -Complex.I ∧ 2*c^2*(1+u)^2+(1-c^2)^2*u=0 ∧
      A/B = -1 ∧ (¬ ∃ z k : ℂ, 1+z=k ∧ 1-z= -k) := by
  dsimp only
  have cval : (1-Complex.I)/(1+Complex.I) = -Complex.I := by
    apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
  rw [cval]
  refine ⟨rfl,?_,?_,minusTwoControl.2.1⟩
  all_goals apply Complex.ext <;> norm_num [pow_two,Complex.mul_re,Complex.mul_im,
    Complex.div_re,Complex.div_im,Complex.normSq_apply]

#print axioms appendixRatioFault
#print axioms existsCorrection
#print axioms rectangle
#print axioms squarePermanent
#print axioms minusTwoControl
#print axioms appendixHadamard
end
end Frontier.Ising.FieldReplacement
