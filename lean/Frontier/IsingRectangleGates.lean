import Frontier.IsingRectangleTransfer
namespace Frontier.Ising.Rectangle
open Complex Frontier.Ising.Port Frontier.Ising.Assembly Finset
noncomputable section

def portSites : Finset ℕ := {0,1,2}
def atPort (s : Config) : Spin := (s 0,s 1,s 2)
def portLift : Bond → C
  | .idle => .idle
  | .hor .top z => .H 0 z
  | .hor .mid z => .H 1 z
  | .hor .bot z => .H 2 z
  | .ver .upper z => .V 0 z
  | .ver .lower z => .V 1 z

theorem factorPort {h} (hh : 2<h) (k : Config) :
    mode h k = fun s => rest h portSites k s * character (atPort k) (atPort s) := by
  funext s
  have mem : portSites ⊆ range h := by intro j hj; simp [portSites] at hj; rcases hj with rfl|rfl|rfl <;> simp <;> omega
  rw [←restMode mem]
  congr 1
  simp [portSites,piece,atPort,character,parity]
  cases k 0 <;> cases k 1 <;> cases k 2 <;> cases s 0 <;> cases s 1 <;> cases s 2 <;>
    norm_num [charSign]

theorem liftedCore (h : ℕ) (k : Config) (bs : List Bond) (w : Wave) :
    runCols (bs.map portLift) (fun s => rest h portSites k s*w (atPort s)) =
      fun s => rest h portSites k s * raw bs w (atPort s) := by
  induction bs generalizing w with
  | nil => rfl
  | cons b bs ih =>
    have step : phys (portLift b) (fun s => rest h portSites k s*w (atPort s)) =
      fun s => rest h portSites k s*Port.column b w (atPort s) := by
      have a : 0∈portSites := by decide
      have d : 1∈portSites := by decide
      have e : 2∈portSites := by decide
      funext s
      cases b with
      | idle => dsimp [portLift,phys,base,Port.column,bare,atPort]; ring
      | hor r z =>
        cases r <;> simp only [phys,base,portLift,Port.column,bare,Port.flip,atPort,restFixed a,restFixed d,
          restFixed e,toggleHere,toggleAway (by decide : 0≠1),toggleAway (by decide : 0≠2),
          toggleAway (by decide : 1≠0),toggleAway (by decide : 1≠2),
          toggleAway (by decide : 2≠0),toggleAway (by decide : 2≠1)] <;> by_cases hf : s 1 = true <;> simp only [hf,ite_true] <;> ring
      | ver r z =>
        cases r <;> cases ha : s 0 <;> cases hb : s 1 <;> cases hc : s 2 <;>
          simp [phys,base,portLift,Port.column,bare,different,atPort,ha,hb,hc] <;> ring
    change runCols (bs.map portLift) (phys (portLift b) _) = _
    rw [step,ih]; rfl

theorem coreMode {h} (hh : 2<h) (η : ℂ) (k : State) (hs : k.bits 0=false) :
    runCols ((core (ratio η)).map portLift) (signedMode h k) = fun s =>
      parityWeight η (k.bits 1) (k.bits 2) * signedMode h k s := by
  unfold signedMode
  rw [runScale,factorPort hh,liftedCore,parityOnCharacter]
  funext s; simp only [atPort,parity,hs,Bool.false_xor,parityWeight]; ring

theorem pairDiagonal {h r} (hr : r+1<h) (k : State) (es : List E) (c : ℂ)
    (he : word es (ch (k.bits r) (k.bits (r+1))) = fun s => c*ch (k.bits r) (k.bits (r+1)) s) :
    runCols (twoCols r es) (signedMode h k) = fun s => κ^es.length*c*signedMode h k s := by
  unfold signedMode
  rw [runScale,factorPair hr,pairRun,he]
  funext s; ring

theorem singlePhase {h r} (hr : r+1<h) (k : State) (η : ℂ) :
    runCols (packet (.H r (ratio η))) (signedMode h k) =
    fun s => phaseAt η (k.bits r)*signedMode h k s := by
  have one : word [.h₀ (ratio η)] (ch (k.bits r) (k.bits (r+1))) = fun s =>
    (1+ratio η*charSign (k.bits r))*ch (k.bits r) (k.bits (r+1)) s := by
    funext ⟨u,v⟩
    cases k.bits r <;> cases k.bits (r+1) <;> cases u <;> cases v <;> simp [word,act,ch,charSign] <;> ring
  simpa [twoCols,packet,lifted,phaseAt] using pairDiagonal hr k _ _ one

def routedCols (η : ℂ) (p q : ℕ) :=
  packet (.H (lead p) (ratio η)) ++ packet (.H (lead q) (ratio η)) ++
  swapPath (route p q) ++ (core (ratio η)).map portLift ++ swapPath (route p q).reverse

def routeScale (η : ℂ) (p q : ℕ) := (8*κ^8)^(2*(route p q).length) * paperScale η

theorem routedMode {b p q} (hpq : p<q) (hq : q<b) (η : ℂ) (hm : 1+η≠0) (k : State)
    (hs : k.bits 0=false) :
    runCols (routedCols η p q) (signedMode (1+2*b) k) = fun s =>
      routeScale η p q*(if k.bits (lead p) && k.bits (lead q) then η^2 else 1)*
        signedMode (1+2*b) k s := by
  have safe := fun r (hr : r ∈ route p q) => (safeSwaps hpq hq hr).2
  have back := fun r (hr : r ∈ (route p q).reverse) => safe r (by simpa using hr)
  have pp : lead p+1<1+2*b := by unfold lead; omega
  have qq : lead q+1<1+2*b := by unfold lead; omega
  have front := ports p q hpq k
  have spec := front.2.2.trans hs
  have weights := congrArg Prod.fst (homeRailInteraction η hm p q hpq k)
  simp only [routedGate _ _ hpq] at weights
  unfold routedCols
  simp only [runAppend,singlePhase pp,singlePhase qq,runScale,pathMode _ safe,
    coreMode (by omega : 2<1+2*b) _ _ spec,pathMode _ back,undo,front.1,front.2.1,List.length_reverse]
  funext s
  simp only [routeScale,two_mul,pow_add]
  linear_combination (norm := ring) (8*κ^8)^(route p q).length*(8*κ^8)^(route p q).length*
    signedMode (1+2*b) k s * weights
end
end Frontier.Ising.Rectangle
