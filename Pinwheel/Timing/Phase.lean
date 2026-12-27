import Pinwheel.Timing.Closure

/-! How much hold slack can moving entire clock leaves recover?
Offsets are signed and unbounded. All the pins of a leaf move together.
Other propagation and checking delays stay fixed. -/
namespace Pinwheel.Timing.Phase

open Pinwheel.Timing.Closure

/-- Even with arbitrary gains on the two data paths, the sum of their
hold slacks does not depend on the chosen leaf phases. -/
theorem conserved (p q : HoldPath α) (a : p.capture = q.launch) (b : p.launch = q.capture)
    (offset : α → Int) (x y : Int) :
    p.rephase offset + x + (q.rephase offset + y) = p.slack + x + q.slack + y := by
  simp only [HoldPath.rephase, a, b]
  omega

/-- Exact for this pair in isolation. It remains a necessary condition
when other paths, setup constraints or physical limits are added. -/
theorem pair [DecidableEq α] (p q : HoldPath α)
    (a : p.capture = q.launch) (b : p.launch = q.capture) (different : q.launch ≠ q.capture)
    (x y g : Int) :
    (∃ offset, g ≤ p.rephase offset + x ∧ g ≤ q.rephase offset + y) ↔
      2 * g ≤ p.slack + x + q.slack + y := by
  refine ⟨fun ⟨offset, hp, hq⟩ => ?_, fun h => ?_⟩
  rw [← conserved p q a b offset x y]
  omega
  refine ⟨fun v => if v = q.launch then g - q.slack - y else 0, ?_⟩
  simp [HoldPath.rephase, a, b, Ne.symm different]
  omega

end Pinwheel.Timing.Phase
