import Frontier.IsingRectangleSchedule
import Frontier.IsingRectangleCounts
namespace Frontier.Ising.Rectangle
open Complex Frontier.Ising.Port Frontier.Ising.Assembly Finset
noncomputable section

def swapsUnit : ℂ := 8*κ^8
def offsetScale (n : ℕ) (k : Fin n.size) := κ^(offsetEdges (special n k)).length*offsetUnit (special n k)
def lineSum (n : ℕ) (l : Fin (2*n)) (entries : Fin n → Fin n × Fin n) :=
  ∑ k : Fin n.size, ∑ i : Fin n,
    (route (address (entries i).1 (entries i).2) (aux n n.size l.val k.val)).length

def sameLine (n : ℕ) := ∏ k : Fin n.size, offsetScale n k*(paperScale (digitPhase n k))^n

theorem lineScalar (n : ℕ) (l : Fin (2*n)) (entries : Fin n → Fin n × Fin n) :
    (line n l entries).scalar = swapsUnit^(2*lineSum n l entries)*sameLine n := by
  simp only [line,batchScalar,group,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    offset,interaction,routeScale,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_pow_eq_pow_sum,←mul_sum]
  unfold sameLine offsetScale lineSum swapsUnit special offsetValue
  rw [←prod_pow_eq_pow_sum]
  rw [←prod_mul_distrib]
  simp only [prod_mul_distrib]; ring

theorem middleScalar {n} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (middle A).scalar = (κ^7*(4*I))^(n*n)*swapsUnit^(2*paperS n n.size)*sameLine n^(2*n) := by
  simp only [middle,group,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    batchScalar,entry,lineScalar,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,
    ←mul_sum,←pow_mul]
  change _ * ((swapsUnit^(2*rowLength n n.size) * sameLine n^n) *
      (swapsUnit^(2*colLength n n.size)*sameLine n^n)) = _
  rw [←swapCount hn, Nat.mul_add,pow_add,show 2*n=n+n by omega,pow_add]
  ring

def digitUnit (n : ℕ) (k : Fin n.size) :=
  if k.val+1=n.size then 2*I else 2/(1+(digitPhase n k)^(-2:ℤ))
def phaseUnit (n : ℕ) (k : Fin n.size) :=
  4096*(-72/11:ℂ)^6*digitPhase n k/(1+digitPhase n k)^3
def digitEdges (n : ℕ) (k : Fin n.size) := 1+(if k.val+1=n.size then 1 else 0)
theorem offsetPaper (n : ℕ) (k : Fin n.size) :
    offsetScale n k = κ^(digitEdges n k)*digitUnit n k := by
  unfold offsetScale offsetEdges offsetUnit digitEdges digitUnit
  by_cases h : k.val+1=n.size
  · simp [h,(specialIff n k).mpr h]
  · simp only [h,mt (specialIff n k).mp h,ite_false]; rfl
theorem phasePaper (n : ℕ) (k : Fin n.size) :
    paperScale (digitPhase n k) = κ^47 * phaseUnit n k := by unfold paperScale phaseUnit; ring

theorem digitCount {n} (hn : 0<n) : (∑ k : Fin n.size, digitEdges n k) = n.size+1 := by
  have pos := Nat.size_pos.mpr hn
  let last : Fin n.size := ⟨n.size-1,by omega⟩
  have iffLast (k : Fin n.size) : k.val+1=n.size ↔ k=last := by
    dsimp [last]; constructor
    · intro h; apply Fin.ext; simp; omega
    · rintro rfl; simp; omega
  simp [digitEdges,sum_add_distrib,iffLast]

theorem uniformLine {n} (hn : 0<n) :
    sameLine n = κ^(n.size+1 + 47*n*n.size) *
      ((∏ k : Fin n.size, digitUnit n k)*(∏ k : Fin n.size, phaseUnit n k)^n) := by
  simp only [sameLine,offsetPaper,phasePaper,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,
    digitCount hn,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,prod_pow,←pow_mul,pow_add]
  norm_cast
  ring

def edgeCount (n : ℕ) := 2*count n+7*(n*n)+2*n*(n.size+1)+47*(2*(n*n)*n.size)+16*paperS n n.size
def manuscriptScale (n : ℕ) : ℂ :=
  2*(2^n.size:ℂ)^(2*n)*(4*I)^(n*n)*κ^(edgeCount n+1)*8^(2*paperS n n.size)*
    ∏ k : Fin n.size, digitUnit n k^(2*n) * phaseUnit n k^(2*(n*n))

theorem wholeRectangle {n} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ) :
    rectangle A = manuscriptScale n*A.permanent := by
  rw [rectangleProduct hn,middleScalar hn,uniformLine hn]
  simp only [manuscriptScale,swapsUnit,mul_pow,←pow_mul,prod_mul_distrib,prod_pow]
  have ex : edgeCount n+1 = (2*count n+1)+7*(n*n)+8*(2*paperS n n.size)+
      (n.size+1+47*n*n.size)*(2*n) := by unfold edgeCount; ring
  rw [ex]
  simp only [pow_add,show n*(2*n)=2*(n*n) by ring]
  ring

#print axioms wholeRectangle
end
end Frontier.Ising.Rectangle
