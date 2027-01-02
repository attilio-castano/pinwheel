import PinwheelWitness.FiveClosure

/-! The iff has no assumptions about the transition graph, reference
codebook, aggregate order, maximum word length or search results. -/
namespace Pinwheel.Collective.Five

open Colors Feedback
open Feedback.Rate (fiveVerified wide)

theorem noTriangle : Excludes := by
  exact closed.excludes sound fiveVerified matchesRows ⟨by decide,by decide +kernel⟩

theorem twoMasksOnly {n d : Nat} {f : SetOf n → Bool} {x : SetOf n}
    (loss : f x = false) (step : 0 < d) : Premium f d ↔ Two f := by
  exact classification OrderPrice.five noTriangle loss step

end Pinwheel.Collective.Five
