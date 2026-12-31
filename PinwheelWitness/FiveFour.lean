import Pinwheel.Collective.FiveFour
import PinwheelWitness.Feedback

/-! No assumptions on the row maps or the two vectors of signed charges. -/
namespace Pinwheel.Collective.Five

open Colors Feedback

variable {n m : Nat} {f : SetOf n → Four} {p : SetOf n → FourFee}

theorem exactMerges : Issues m f p ↔ ∀ x, 4 ≤ rank (f x) + m := by
  exact depthLaw Index.all_maps

theorem allFour (f : SetOf n → Four) (p : SetOf n → FourFee) :
    FourProgram f p := by
  exact four Index.all_maps f p

end Pinwheel.Collective.Five
