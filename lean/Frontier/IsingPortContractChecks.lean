import Frontier.IsingPortContraction

-- Closed, separately kernel-checked column contractions on the eight
-- three-spin Walsh characters. The second branch flips the middle spin.
namespace Frontier.Ising.Port
def gain : ℤ := 292162779488452608
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000
private theorem keep000 : intRun after (intRun before (walsh (false,false,false))) =
    times gain (walsh (false,false,false)) := by decide_cbv
private theorem flip000 : intRun after (midFlip (intRun before (walsh (false,false,false)))) =
    times gain (walsh (false,false,false)) := by decide_cbv
private theorem keep001 : intRun after (intRun before (walsh (false,false,true))) =
    times gain (walsh (false,false,true)) := by decide_cbv
private theorem flip001 : intRun after (midFlip (intRun before (walsh (false,false,true)))) =
    times (-gain) (walsh (false,false,true)) := by decide_cbv
private theorem keep010 : intRun after (intRun before (walsh (false,true,false))) =
    times gain (walsh (false,true,false)) := by decide_cbv
private theorem flip010 : intRun after (midFlip (intRun before (walsh (false,true,false)))) =
    times (-gain) (walsh (false,true,false)) := by decide_cbv
private theorem keep011 : intRun after (intRun before (walsh (false,true,true))) =
    times gain (walsh (false,true,true)) := by decide_cbv
private theorem flip011 : intRun after (midFlip (intRun before (walsh (false,true,true)))) =
    times gain (walsh (false,true,true)) := by decide_cbv
private theorem keep100 : intRun after (intRun before (walsh (true,false,false))) =
    times gain (walsh (true,false,false)) := by decide_cbv
private theorem flip100 : intRun after (midFlip (intRun before (walsh (true,false,false)))) =
    times (-gain) (walsh (true,false,false)) := by decide_cbv
private theorem keep101 : intRun after (intRun before (walsh (true,false,true))) =
    times gain (walsh (true,false,true)) := by decide_cbv
private theorem flip101 : intRun after (midFlip (intRun before (walsh (true,false,true)))) =
    times gain (walsh (true,false,true)) := by decide_cbv
private theorem keep110 : intRun after (intRun before (walsh (true,true,false))) =
    times gain (walsh (true,true,false)) := by decide_cbv
private theorem flip110 : intRun after (midFlip (intRun before (walsh (true,true,false)))) =
    times gain (walsh (true,true,false)) := by decide_cbv
private theorem keep111 : intRun after (intRun before (walsh (true,true,true))) =
    times gain (walsh (true,true,true)) := by decide_cbv
private theorem flip111 : intRun after (midFlip (intRun before (walsh (true,true,true)))) =
    times (-gain) (walsh (true,true,true)) := by decide_cbv
theorem checkedBranches (k : Spin) :
    intRun after (intRun before (walsh k)) = times gain (walsh k) ∧
    intRun after (midFlip (intRun before (walsh k))) =
      times (if parity k then -gain else gain) (walsh k) := by
  obtain ⟨a,b,c⟩ := k
  cases a <;> cases b <;> cases c
  · exact ⟨keep000,flip000⟩
  · exact ⟨keep001,flip001⟩
  · exact ⟨keep010,flip010⟩
  · exact ⟨keep011,flip011⟩
  · exact ⟨keep100,flip100⟩
  · exact ⟨keep101,flip101⟩
  · exact ⟨keep110,flip110⟩
  · exact ⟨keep111,flip111⟩
#print axioms checkedBranches
end Frontier.Ising.Port
