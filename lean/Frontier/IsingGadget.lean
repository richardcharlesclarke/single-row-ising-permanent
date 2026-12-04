import Frontier.Ising
import Mathlib.Tactic.LinearCombination

/-! The field gadget as an actual word of physical columns. All scalars are
nonzero, all bond weights may be complex, and both spin channels are retained. -/
namespace Frontier.Ising.Attack
open Frontier.Ising
abbrev ident := diag 1 1
def sm (k : ℂ) (A : M) : M := ⟨k*A.tl,k*A.tr,k*A.bl,k*A.br⟩
def H : M := ⟨1,1,1,-1⟩
def word (h : ℂ) : List ℂ → M
  | [] => ident
  | z :: zs => mul (column h z) (word h zs)

private theorem assoc (A B C : M) : mul (mul A B) C = mul A (mul B C) := by
  ext <;> simp [mul] <;> ring
private theorem word_append (h : ℂ) (xs ys : List ℂ) :
    word h (xs++ys) = mul (word h xs) (word h ys) := by
  induction xs with
  | nil => simp [word, ident, diag, mul]
  | cons z zs ih => simp [word, ih, assoc]

def Reach (h : ℂ) (A : M) := ∃ zs k, k ≠ 0 ∧ word h zs = sm k A

private theorem raw (h z : ℂ) : Reach h (column h z) := by
  exact ⟨[z],1,one_ne_zero, by ext <;> simp [word, mul, ident, diag, sm]⟩

private theorem join {h A B} (ha : Reach h A) (hb : Reach h B) : Reach h (mul A B) := by
  obtain ⟨xs,k,hk,hx⟩ := ha
  obtain ⟨ys,l,hl,hy⟩ := hb
  refine ⟨xs++ys,k*l,mul_ne_zero hk hl,?_⟩
  rw [word_append,hx,hy]; ext <;> simp [sm,mul] <;> ring

private theorem rescale {h A B k} (ha : Reach h A) (hk : k ≠ 0) (he : A = sm k B) :
    Reach h B := by
  obtain ⟨xs,l,hl,hx⟩ := ha
  exact ⟨xs,l*k,mul_ne_zero hl hk,by rw [hx,he]; ext <;> simp [sm] <;> ring⟩

private theorem idle (h : ℂ) : Reach h (field h) := by
  have hz : column h 0 = field h := by ext <;> simp [column, field, bond, diag, mul]
  exact hz ▸ raw h 0

private theorem bare {h : ℂ} (h0 : h ≠ 0) (hm : h ≠ -1) (z : ℂ) : Reach h (bond z) := by
  obtain ⟨a,_,hk,ha⟩ := realizable h h0 hm
  have hb : Reach h (block h a) :=
    join (join (join (raw h (-a)) (raw h (-a))) (idle h)) (join (raw h a) (raw h a))
  apply rescale (join hb (raw h z)) hk
  change mul (block h a) (mul (field h) (bond z)) = _
  rw [←assoc,ha]; ext <;> simp [sm,mul,diag,bond]

-- Basis change A ↦ H A H / 2, sending occupation coordinates to spin coordinates.
noncomputable def change (A : M) := sm (1/2) (mul (mul H A) H)
private theorem change_mul (A B : M) : change (mul A B) = mul (change A) (change B) := by
  ext <;> simp [change,sm,mul,H] <;> ring
private def Occ (h : ℂ) (A : M) := Reach h (change A)
private theorem occJoin {h A B} (hA : Occ h A) (hB : Occ h B) : Occ h (mul A B) := by
  unfold Occ; rw [change_mul]; exact join hA hB
private theorem occScale {h A B k} (hA : Occ h A) (hk : k ≠ 0) (eq : A = sm k B) : Occ h B := by
  apply rescale hA hk
  rw [eq]; ext <;> simp [change,sm,mul,H] <;> ring

private theorem diagonalRatio {h : ℂ} (h0 : h ≠ 0) (hm : h ≠ -1) (q : ℂ) :
    Occ h (diag 1 q) := by
  have ordinary (x : ℂ) (hx : 1+x ≠ 0) : Occ h (diag 1 x) := by
    apply rescale (bare h0 hm ((1-x)/(1+x))) (show 2/(1+x) ≠ 0 from div_ne_zero (by norm_num) hx)
    ext <;> simp [change,sm,mul,H,bond,diag] <;> field_simp <;> ring
  by_cases hq : 1+q = 0
  · have hi : 1+Complex.I ≠ 0 := by intro hh; have := congrArg Complex.re hh; norm_num at this
    have eq : mul (diag 1 Complex.I) (diag 1 Complex.I) = diag 1 q := by
      ext <;> simp [mul,diag,Complex.I_mul_I]; linear_combination -hq
    exact eq ▸ occJoin (ordinary _ hi) (ordinary _ hi)
  · exact ordinary _ hq

-- Existence of a usable root, including repeated-root cases.
private theorem hadamardRoot (c : ℂ) (hc : c ≠ 0) (hc2 : 1-c^2 ≠ 0) :
    ∃ u : ℂ, 2*c^2*(1+u)^2+(1-c^2)^2*u = 0 ∧ u ≠ -1 := by
  let A := 2*c^2
  let B := 4*c^2+(1-c^2)^2
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (B^2-4*A^2) (by decide : 0<2)
  have hA : A ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hc)
  let u := (-B+s)/(2*A)
  have quad : A*u^2+B*u+A = 0 := by
    dsimp [u]; field_simp; linear_combination hs
  have eq : 2*c^2*(1+u)^2+(1-c^2)^2*u = 0 := by
    dsimp [A,B] at quad; linear_combination quad
  refine ⟨u,eq,?_⟩
  intro e; rw [e] at eq
  apply pow_ne_zero 2 hc2; linear_combination -eq

theorem hadamardReachable (h : ℂ) (h0 : h ≠ 0) (h1 : h ≠ 1) (hm : h ≠ -1) :
    Reach h H := by
  let c := (1-h)/(1+h)
  have den : 1+h ≠ 0 := by intro e; exact hm (by linear_combination e)
  have hc : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm h1)) den
  have hc2 : 1-c^2 ≠ 0 := by
    intro he; apply h0
    dsimp [c] at he; field_simp at he; linear_combination he / 4
  obtain ⟨u,eq,hu⟩ := hadamardRoot c hc hc2
  have hM : Occ h (bond c) := by
    apply rescale (idle h) (show (1+h)/2 ≠ 0 from div_ne_zero den (by norm_num))
    ext <;> simp [change,sm,mul,H,bond,field,diag,c] <;> field_simp <;> ring_nf; simp
  let A := 1+c^2*u
  let B := c*(1+u)
  let D := c^2+u
  have hB : B ≠ 0 := mul_ne_zero hc (by intro e; exact hu (by linear_combination e))
  have e : A*D = -B^2 := by dsimp [A,B,D]; linear_combination eq
  have hA : A ≠ 0 := by intro ha; rw [ha,zero_mul] at e; exact pow_ne_zero 2 hB (by linear_combination e)
  have g := occJoin (occJoin hM (diagonalRatio h0 hm u)) hM
  have result := occJoin (occJoin (diagonalRatio h0 hm (A/B)) g) (diagonalRatio h0 hm (A/B))
  have target : Occ h H := by
    apply occScale result hA
    have gEq : mul (mul (bond c) (diag 1 u)) (bond c) = (⟨A,B,B,D⟩ : M) := by
      ext <;> simp [A,B,D,mul,bond,diag] <;> ring
    rw [gEq]
    ext <;> simp [mul,diag,sm,H] <;> field_simp; exact e
  have hch : change H = H := by ext <;> norm_num [change,H,sm,mul]
  unfold Occ at target; rwa [hch] at target

-- A spin-diagonal correction after a column at h can supply any target
-- fugacity. The occupation diagonal proof also handles ratio -1.
theorem fieldCorrection (h q : ℂ) (h0 : h≠0) (h1 : h≠1) (hm : h≠ -1) :
    Reach h (diag 1 q) := by
  have had := hadamardReachable h h0 h1 hm
  have mid : Reach h (change (diag 1 q)) := diagonalRatio h0 hm q
  apply rescale (join (join had mid) had) (show (2:ℂ) ≠ 0 by norm_num)
  ext <;> simp [change,H,mul,sm,diag] <;> ring

-- At h=1 all physical words preserve the exchange symmetry of the two spins.
theorem exceptionalOne : ¬ Reach 1 H := by
  have symm (zs : List ℂ) : (word 1 zs).tl = (word 1 zs).br ∧ (word 1 zs).tr = (word 1 zs).bl := by
    induction zs with
    | nil => simp [word, ident,diag]
    | cons z zs ih => simp [word,column,field,diag,bond,mul,ih.1,ih.2]; ring_nf; simp
  rintro ⟨zs,k,hk,eq⟩
  have h := (symm zs).1
  rw [eq] at h
  exact hk (by simp [sm,H] at h; linear_combination h / 2)

-- Every nonempty word at zero field fugacity discards the second output.
private theorem exceptionalZero : ¬ Reach 0 H := by
  rintro ⟨zs,k,hk,e⟩
  cases zs with
  | nil =>
    have he := congrArg M.tr e
    simp [word,ident,diag,sm,H] at he
    exact hk he.symm
  | cons z zs =>
    have he := congrArg M.bl e
    simp [word,column,field,diag,mul,sm,H] at he
    exact hk he.symm

-- At h=-1, multiplying by a column alternates the two signs in this
-- exchange symmetry. Neither sign is compatible with a nonzero Hadamard.
private theorem exceptionalMinusOne : ¬ Reach (-1) H := by
  let form (A : M) (s : ℂ) := A.br=s*A.tl ∧ A.bl=s*A.tr
  have symm (zs : List ℂ) : form (word (-1) zs) 1 ∨ form (word (-1) zs) (-1) := by
    induction zs with
    | nil => left; simp [form,word,ident,diag]
    | cons z zs ih =>
      rcases ih with h|h
      · right
        obtain ⟨a,b⟩ := h
        simp [form,word,column,field,diag,bond,mul,a,b]
      · left
        obtain ⟨a,b⟩ := h
        simp [form,word,column,field,diag,bond,mul,a,b]; constructor <;> ring
  rintro ⟨zs,k,hk,eq⟩
  have hh := symm zs
  rw [eq] at hh
  rcases hh with h|h
  · have he := h.1
    simp [sm,H] at he
    exact hk (by linear_combination -he / 2)
  · have he := h.2
    simp [sm,H] at he
    exact hk (by linear_combination he / 2)

theorem exactHadamardCriterion (h : ℂ) : Reach h H ↔ h≠0 ∧ h≠1 ∧ h≠ -1 := by
  constructor
  · intro reach
    exact ⟨fun e => exceptionalZero (e ▸ reach), fun e => exceptionalOne (e ▸ reach),
           fun e => exceptionalMinusOne (e ▸ reach)⟩
  · rintro ⟨h0,h1,hm⟩
    exact hadamardReachable h h0 h1 hm

#print axioms exactHadamardCriterion
#print axioms hadamardReachable
#print axioms exceptionalOne
end Frontier.Ising.Attack
