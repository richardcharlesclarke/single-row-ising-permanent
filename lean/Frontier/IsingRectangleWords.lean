import Frontier.IsingPortDigit

namespace Frontier.Ising.Rectangle
open Complex Frontier.Ising.Port
noncomputable section

-- Every normalized edge in these words has a seven-column field cancellation
-- tail. The field row can be inside or outside the two active rails.
theorem fieldPacket {S : Type} (spin : S → Bool) (flip : S → S)
    (ht : ∀ s, spin (flip s) = !(spin s)) (hi : Function.Involutive flip)
    (u : S → ℂ) (s : S) :
    let D := fun (v : S → ℂ) x => (if spin x then 2 else 1)*v x
    let H := fun (z : ℂ) (v : S → ℂ) x => D (fun y => v y+z*v (flip y)) x
    ([1/3,-3/4,3,0,1/3,-3/4,3] : List ℂ).foldl (fun v z => H z v) (D u) s = κ*u s := by
  dsimp only [List.foldl_cons,List.foldl_nil]
  simp only [hi s,ht s]
  cases spin s <;> norm_num [κ] <;> ring

abbrev Two := Bool × Bool
abbrev W := Two → ℂ
def ch (a b : Bool) (s : Two) := charSign (a && s.1)*charSign (b && s.2)
inductive E | h₀ (z : ℂ) | h₁ (z : ℂ) | v (z : ℂ)
def act : E → W → W
  | .h₀ z,u,s => u s + z*u (!s.1,s.2)
  | .h₁ z,u,s => u s + z*u (s.1,!s.2)
  | .v z,u,s => (if s.1=s.2 then 1 else z)*u s
def word (es : List E) (u : W) := es.foldl (fun w e => act e w) u
def swapEdges : List E := [.h₀ I,.h₁ I,.v (-I),.h₀ (-I),.h₁ (-I),.v (-I),.h₀ I,.h₁ I]
def varEdges (x : ℂ) : List E := [.h₀ I,.v (-I),.h₀ I,.v x,.h₀ I,.v (-I),.h₀ I]

theorem swapExact (a b : Bool) :
    word swapEdges (ch a b) = fun s => 8*charSign (a && b)*ch b a s := by
  funext ⟨u,v⟩
  cases a <;> cases b <;> cases u <;> cases v <;>
    apply Complex.ext <;> norm_num [word,swapEdges,act,List.foldl,ch,charSign,Complex.mul_re,Complex.mul_im]

theorem variableExact (x : ℂ) (a : Bool) :
    word (varEdges x) (ch a a) = fun s => 4*I*(if a then x else 1)*ch a a s := by
  funext ⟨u,v⟩
  cases a <;> cases u <;> cases v <;> apply Complex.ext <;>
    norm_num [word,varEdges,act,List.foldl,ch,charSign,Complex.mul_re,Complex.mul_im] <;> ring

-- Offset weight [1,w]. At w=-1 the emitter uses two i bonds.
def offsetEdges (w : ℂ) : List E :=
  if w= -1 then [.h₀ I,.h₀ I] else [.h₀ ((1-w)/(1+w))]
def offsetUnit (w : ℂ) := if w= -1 then 2*I else 2/(1+w)
theorem offsetExact (w : ℂ) (a b : Bool) :
    word (offsetEdges w) (ch a b) = fun s => offsetUnit w*(if a then w else 1)*ch a b s := by
  funext ⟨u,v⟩
  by_cases h : w= -1
  · subst w; cases a <;> cases b <;> cases u <;> cases v <;>
      norm_num [word,offsetEdges,offsetUnit,List.foldl,act,ch,charSign,Complex.I_sq] <;>
      apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  have hn : 1+w≠0 := by intro z; apply h; linear_combination z
  cases a <;> cases b <;> cases u <;> cases v <;>
    simp [word,offsetEdges,offsetUnit,h,act,ch,charSign] <;> field_simp <;> ring

def matchSpin (s : Two) : ℂ := if s.1=s.2 then 1 else 0
theorem endProjector (s : Two) :
    matchSpin s = (∑ a : Bool, ch a a s)/2 := by
  obtain ⟨u,v⟩ := s; cases u <;> cases v <;> norm_num [matchSpin,ch,charSign]

#print axioms swapExact
#print axioms variableExact
end
end Frontier.Ising.Rectangle
