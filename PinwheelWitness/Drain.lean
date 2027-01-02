import Pinwheel.Collective.DrainRows

/-! Finite kernel checks for the drain curves. -/
namespace Pinwheel.Collective.Feedback.Drain

set_option maxRecDepth 8000 in
theorem correct : Correct := by
  unfold Correct
  decide +kernel

end Pinwheel.Collective.Feedback.Drain
