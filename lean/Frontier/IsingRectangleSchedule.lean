import Frontier.IsingRectangleGates
import Frontier.IsingRectangleEnds
namespace Frontier.Ising.Rectangle
open Complex Frontier.Ising.Port Frontier.Ising.Assembly Finset
noncomputable section

structure Segment where
  cols : List C
  scalar : ℂ
  ideal : Gate
def group (xs : List Segment) : Segment :=
  ⟨xs.flatMap Segment.cols,(xs.map Segment.scalar).prod, series (xs.map Segment.ideal)⟩
def batch {n} (f : Fin n → Segment) := group (List.ofFn f)
def models (h : ℕ) (s : State) (g : Segment) :=
  (g.ideal s).2=s ∧ runCols g.cols (signedMode h s) =
    fun t => g.scalar * (g.ideal s).1 * signedMode h s t
theorem groupModels {h s} (xs : List Segment) (good : ∀ x ∈ xs, models h s x) :
    models h s (group xs) := by
  induction xs with
  | nil => simp [models,group,series,runCols]
  | cons g gs ih =>
    obtain ⟨gfix,gw⟩ := good g (by simp)
    obtain ⟨fix,w⟩ := ih (fun x hx => good x (by simp [hx]))
    unfold models
    simp only [group,List.flatMap_cons,List.map_cons,List.prod_cons,series,gfix,runAppend,gw,runScale]
    change _ ∧ (fun t => _ * runCols (group gs).cols (signedMode h s) t) = _
    rw [w]; constructor
    · exact fix
    · funext t; dsimp only [group]; ring

theorem batchModels {n h s} (f : Fin n → Segment) (good : ∀ i, models h s (f i)) :
    models h s (batch f) := by
  apply groupModels
  intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact good i

@[simp] theorem batchIdeal {n} (f : Fin n → Segment) :
    (batch f).ideal = loop (fun i => (f i).ideal) := by simp [batch,group,loop,List.map_ofFn,Function.comp_def]
@[simp] theorem batchScalar {n} (f : Fin n → Segment) :
    (batch f).scalar = ∏ i, (f i).scalar := by simp [batch,group,List.map_ofFn,Function.comp_def,List.prod_ofFn]

def count (n : ℕ) := n*n+2*n*n.size
def height (n : ℕ) := 1+2*count n
def entry (p : ℕ) (a : ℂ) : Segment :=
  ⟨twoCols (lead p) (varEdges a),κ^7*(4*I),fun s => (if s.bits (lead p) then a else 1,s)⟩
def offsetValue (n : ℕ) (k : Fin n.size) := (digitPhase n k)^(-2:ℤ)
def offset (n q : ℕ) (k : Fin n.size) : Segment :=
  let w := offsetValue n k
  ⟨twoCols (lead q) (offsetEdges w),κ^(offsetEdges w).length*offsetUnit w,
    weight (compilerRoot n) q (-2*(2:ℤ)^k.val)⟩
def interaction (n p q : ℕ) (k : Fin n.size) : Segment :=
  ⟨routedCols (digitPhase n k) p q,routeScale (digitPhase n k) p q,
    triple (compilerRoot n) k.val p q⟩

theorem entryModels {n p} (hp : p<count n) (a : ℂ) (x : Fin (count n) → Bool) :
    models (height n) (rails x) (entry p a) := by
  let i : Fin (count n) := ⟨p,hp⟩
  have equal := (railRead x i).2.trans (railRead x i).1.symm
  change (rails x).bits (lead p+1) = (rails x).bits (lead p) at equal
  refine ⟨rfl,?_⟩
  have hr : lead p+1<height n := by unfold height lead; omega
  have eqc : word (varEdges a) (ch ((rails x).bits (lead p)) ((rails x).bits (lead p+1))) =
      fun t => 4*I*(if (rails x).bits (lead p) then a else 1)*
        ch ((rails x).bits (lead p)) ((rails x).bits (lead p+1)) t := by rw [equal]; apply variableExact
  simpa only [entry,show (varEdges a).length=7 from rfl,mul_assoc] using pairDiagonal hr (rails x) _ _ eqc

theorem offsetModels {n q} (hq : q<count n) (k : Fin n.size) (s : State) :
    models (height n) s (offset n q k) := by
  refine ⟨rfl,?_⟩
  have act := pairDiagonal (h:=height n) (r:=lead q) (by unfold height lead; omega) s _ _
    (offsetExact (offsetValue n k) (s.bits (lead q)) (s.bits (lead q+1)))
  have iden : offsetValue n k = compilerRoot n ^ (-2*(2:ℤ)^k.val) := by
    unfold offsetValue digitPhase
    rw [←zpow_natCast,←zpow_mul]; push_cast; ring_nf
  dsimp only [offset]
  rw [act]
  funext t
  cases h : s.bits (lead q) <;> simp [weight,bval,h,iden,mul_assoc]

theorem phaseIdeal {n p q} (hpq : p<q) (k : Fin n.size) (s : State) :
    triple (compilerRoot n) k.val p q s =
    (if s.bits (lead p) && s.bits (lead q) then (digitPhase n k)^2 else 1,s) := by
  have nz : compilerRoot n ≠ 0 := Complex.exp_ne_zero _
  rw [tripleExact _ nz]
  simp only [routedExponent,(ports _ _ hpq s).1,(ports _ _ hpq s).2.1]
  cases s.bits (lead p) <;> cases s.bits (lead q) <;> simp [bval,digitPhase,←pow_mul]
  rw [←zpow_natCast (compilerRoot n) (2^k.val*2)]
  push_cast; rfl

theorem interactionModels {n p q} (pq : p<q) (hq : q<count n) (k : Fin n.size) (s : State)
    (hz : s.bits 0=false) : models (height n) s (interaction n p q k) := by
  simp only [models,interaction,phaseIdeal pq,routedMode pq hq _ (digitAllowed n k).2 _ hz,height,true_and]

def line (n : ℕ) (l : Fin (2*n)) (entries : Fin n → Fin n × Fin n) :=
  batch fun k : Fin n.size =>
    let q := aux n n.size l.val k.val
    group [offset n q k, batch fun i : Fin n =>
      interaction n (address (entries i).1 (entries i).2) q k]

def middle {n} (A : Matrix (Fin n) (Fin n) ℂ) :=
  group [batch fun i => batch fun j => entry (address i j) (A i j),
    batch fun i : Fin n => line n (rowId i) (fun j => (i,j)),
    batch fun j : Fin n => line n (colId j) (fun i => (i,j))]

theorem middleIdeal {n} (A : Matrix (Fin n) (Fin n) ℂ) :
    (middle A).ideal = schedule (ℓ:=n.size) A (compilerRoot n) := by
  simp [middle,schedule,group,batchIdeal,line,lineProgram,offset,interaction,entry]

theorem middleModels {n} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin (count n) → Bool) :
    models (height n) (rails x) (middle A) := by
  have em (i j : Fin n) : address i j < count n := by unfold count; have := (rowMajor i j).2.2; omega
  have lm (l : Fin (2*n)) (entries : Fin n → Fin n × Fin n) :
      models (height n) (rails x) (line n l entries) := by
    apply batchModels; intro k
    have auxb := auxLayout (n:=n) (ℓ:=n.size) l.isLt k.isLt
    apply groupModels; intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact offsetModels auxb.2.1 k _
    · apply batchModels; intro i
      apply interactionModels (lt_of_lt_of_le (rowMajor _ _).2.2 auxb.1) auxb.2.1
      simp [rails]
  apply groupModels; intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl
  · apply batchModels; intro i; apply batchModels; intro j; exact entryModels (em i j) _ _
  · apply batchModels; intro i; exact lm .. 
  · apply batchModels; intro j; exact lm ..

-- Start with free spins in the first column, including its physical field.
-- The leading packet is the initial field-only column and seven cancellations.
def emitted {n} (A : Matrix (Fin n) (Fin n) ℂ) :=
  packet .idle ++ endCols (count n) ++ (middle A).cols ++ endCols (count n)
def rectangle {n} (A : Matrix (Fin n) (Fin n) ℂ) :=
  freeSum (count n) (runCols (emitted A) (fun _ => 1))

theorem freeLinear {ι : Type} [Fintype ι] (b : ℕ) (f : ι → Amp) :
    freeSum b (fun s => ∑ i, f i s) = ∑ i, freeSum b (f i) := by
  unfold freeSum
  conv_lhs =>
    enter [2,z,2,l]
    rw [sum_comm]
  conv_lhs =>
    enter [2,z]
    rw [sum_comm]
  rw [sum_comm]
theorem freeScalar (b : ℕ) (c : ℂ) (v : Amp) :
    freeSum b (fun s => c*v s) = c*freeSum b v := by simp only [freeSum,mul_sum]

theorem rectangleProduct {n} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) :
    rectangle A = 2*κ^(2*count n+1)*(middle A).scalar*(2^n.size:ℂ)^(2*n)*A.permanent := by
  let b := count n
  let g := middle A
  let f := fun x : Fin b → Bool => (g.ideal (rails x)).1
  have first : runCols (packet .idle ++ endCols b) (fun _ => 1) =
      fun s => (κ*κ^b*(1/2:ℂ)^b)*∑ x : Fin b → Bool, signedMode (height n) (rails x) s := by
    rw [runAppend,packetEq,endActs]
    funext s; simp only [opening,base,height,show count n=b from rfl]; ring
  have mid (x : Fin b → Bool) := (middleModels A x).2
  change ∀ x : Fin b → Bool, runCols g.cols (signedMode (height n) (rails x)) =
    fun s => g.scalar*f x*signedMode (height n) (rails x) s at mid
  have eval : ∑ x : Fin b → Bool, f x = (2^n.size:ℂ)^(2*n)*A.permanent := by
    dsimp only [f,g,b,count]
    rw [middleIdeal]
    exact freeRegisterPermanent hn A
  change freeSum b (runCols (((packet .idle ++ endCols b) ++ g.cols) ++ endCols b) (fun _ => 1)) = _
  rw [runAppend,runAppend,first,runScale,runSum]
  simp only [mid,endActs]
  have distribute (s : Config) :
      κ^b*mask b s*((κ*κ^b*(1/2:ℂ)^b)*∑ x : Fin b → Bool, g.scalar*f x*signedMode (height n) (rails x) s) =
      ∑ x : Fin b → Bool, (κ^b*(κ*κ^b*(1/2:ℂ)^b)*g.scalar*f x)*
          (mask b s*signedMode (height n) (rails x) s) := by
    simp only [mul_sum]; apply sum_congr rfl; intro x _; ring
  change freeSum b (fun s => κ^b*mask b s*((κ*κ^b*(1/2:ℂ)^b)*∑ x : Fin b → Bool,
    g.scalar*f x*signedMode (height n) (rails x) s)) = _
  simp_rw [distribute]
  rw [freeLinear]
  have close (x : Fin b → Bool) : freeSum b (fun s => mask b s*signedMode (height n) (rails x) s) = (2:ℂ)^(b+1) := closing x
  simp only [freeScalar,close,←sum_mul,←mul_sum,eval]
  have cancel : (1/2:ℂ)^b*2^(b+1)=2 := by
    rw [pow_succ,←mul_assoc,←mul_pow]; norm_num
  change _ = 2*κ^(2*b+1)*g.scalar*(2^n.size:ℂ)^(2*n)*A.permanent
  rw [show κ^(2*b+1) = κ^b*κ^b*κ by rw [pow_succ,show 2*b=b+b by omega,pow_add]]
  linear_combination (norm := ring) κ^b*κ^b*κ*g.scalar*(2^n.size:ℂ)^(2*n)*A.permanent*cancel

#print axioms rectangleProduct
end
end Frontier.Ising.Rectangle
