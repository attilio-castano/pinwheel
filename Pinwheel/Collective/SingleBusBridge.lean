import Pinwheel.Collective.SingleBusBallot
import Pinwheel.Collective.SingleBusClosed

/-! Specialize one function of six bits. An out-of-budget marker
and a single effective fault produce the same change to the answer.
Every input where it changes is a split among honest voters. -/
namespace Pinwheel.Collective.SingleBus

namespace Bridge

open Seven

def rule (x : Address) : Bool :=
  decide (x.val % 8 ≠ 0 ∧ x.val / 8 ≠ 0)

/-- The seventh chip reads the table. In the specialized computation
it takes part with input false. -/
def proposals (x : Address) (i : Port) := decide (digit x i.val = 1)

theorem seventh : ∀ x, proposals x 6 = false := by
  decide +kernel

theorem same : ∀ x, rule x = true ↔ Both bank (proposals x) := by
  unfold Both Seven.line
  decide +kernel

theorem short : ∀ x i, (if failed (some 0) i then true else proposals x i) = proposals (force x) i := by
  decide +kernel

variable (x : Address) (e : BallotRun) (v : Bool)

def Fixed (b : Board) :=
  e.delay = b ∧ e.order = Layout.order ∧ e.proposal = proposals x

theorem selected (input : e.active = proposals x) :
    e.Decides v ↔ v = rule x := by
  rw [e.decide_iff,input,← same]
  exact ⟨Bool.eq_iff_iff.mpr, Bool.eq_iff_iff.mp⟩

theorem healthy (b : Board) (fixed : Fixed x e b) (healthy : e.fault = none) :
    e.Decides v ↔ Returns rule x b v .spare Layout.shared := by
  have input : e.active = proposals x := by
    funext i
    simp [BallotRun.active,Echo.value,healthy,failed,fixed.2.2]
  rw [selected x e v input,only _ _ _ _ .spare Layout.shared]
  simp [boardBit,Pitch.slip]

theorem glitch (b : Board) (fixed : Fixed x e b)
    (late : b.lag 4 6 = 3) (early : b.path + b.lag 5 6 = 0)
    (fault : e.fault = some 0) (sink : e.firstFault = true) :
    e.Decides v ↔ Returns rule x b v .plain Layout.shared := by
  have input : e.active = proposals (force x) := by
    funext i
    rw [← short]
    simp only [BallotRun.active,Echo.value,fault,sink,fixed.2.2]
  rw [selected (force x) e v input,only _ _ _ _ .plain Layout.shared,boardBit,
      if_pos (b.phase.2.mpr ⟨late,early⟩)]
  rfl

theorem same_links (b : Board) (fixed : Fixed x e b) (j : Port) :
    Layout.pair bank e.order e.delay j = links b j Layout.shared := by
  rw [fixed.1,fixed.2.1]
  rfl

theorem cases_changed :
    (List.finRange 64).filter (fun a => rule (force a) != rule a) = [8,16,24,32,40,48,56] := by
  decide +kernel

theorem mixed : ∀ a, rule (force a) ≠ rule a →
    ∀ y, ∃ i, failed (some 0) i = false ∧ proposals a i = y := by
  decide +kernel

end Bridge

end Pinwheel.Collective.SingleBus
