import Frontier.IsingEmbedding
namespace Frontier.Ising.Port
open Complex
noncomputable section
abbrev Spin := Bool × Bool × Bool
abbrev Wave := Spin → ℂ
inductive Row | top | mid | bot deriving DecidableEq
inductive Edge | upper | lower deriving DecidableEq
def flip : Row → Spin → Spin
  | .top,(a,b,c) => (!a,b,c)
  | .mid,(a,b,c) => (a,!b,c)
  | .bot,(a,b,c) => (a,b,!c)
def different : Edge → Spin → Bool
  | .upper,(a,b,_) => xor a b
  | .lower,(_,b,c) => xor b c

inductive Bond | idle | hor (r : Row) (z : ℂ) | ver (r : Edge) (z : ℂ)
-- A horizontal edge sums the copy and the single flipped input; a vertical
-- edge weights equal/different bits of the arriving column. Other rows copy.
def bare : Bond → Wave → Wave
  | .idle,v => v
  | .hor r z,v => fun s => v s + z*v (flip r s)
  | .ver r z,v => fun s => (if different r s then z else 1)*v s
def column (b : Bond) (v : Wave) : Wave := fun s =>
  (if s.2.1 then 2 else 1)*bare b v s
def raw (bs : List Bond) (v : Wave) : Wave := bs.foldl (fun w b => column b w) v
def cancelCols : List Bond :=
  ([1/3,-3/4,3,0,1/3,-3/4,3] : List ℂ).map (Bond.hor .mid)
def κ : ℂ := 448/9

theorem cancelExact (b : Bond) (v : Wave) :
    raw (b::cancelCols) v = fun s => κ*bare b v s := by
  funext ⟨a,m,c⟩
  cases m <;> simp [raw,cancelCols,column,bare,flip,κ,List.foldl] <;> ring

inductive Fixed | field | h (r : Row) (a b : ℤ) (d : ℕ)
                        | v (r : Edge) (a b : ℤ) (d : ℕ)
def coeff (a b : ℤ) (d : ℕ) : ℂ := ((a:ℂ)+(b:ℂ)*I)/d
def edgeOf : Fixed → Bond
  | .field => .idle
  | .h r a b d => .hor r (coeff a b d)
  | .v r a b d => .ver r (coeff a b d)
def expand : Fixed → List Bond
  | .field => [.idle]
  | f@(.h ..) | f@(.v ..) => edgeOf f :: cancelCols

def charSign (x : Bool) : ℂ := if x then -1 else 1
def parity (s : Spin) := xor s.1 (xor s.2.1 s.2.2)
def character (k s : Spin) : ℂ :=
  charSign (parity (k.1 && s.1, k.2.1 && s.2.1, k.2.2 && s.2.2))
end
end Frontier.Ising.Port
