import PinwheelWitness.Feedback
import Pinwheel.Collective.FeedbackMinimum

/-! Check all pairs of surviving half-words, then use the transition
theorems to obtain an optimum over arbitrary common-length libraries. -/
namespace Pinwheel.Collective.Feedback.Index

set_option maxRecDepth 50000 in
theorem no_pair : separated = true := by
  decide +kernel

theorem optimal {n : Nat} : Complete n ↔ 24 ≤ n := by
  refine ⟨minimum no_pair, fun h => ?_⟩
  have full := extend all_maps (n-24)
  rwa [Nat.add_sub_of_le h] at full

end Pinwheel.Collective.Feedback.Index
