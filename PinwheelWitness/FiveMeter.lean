import Pinwheel.Collective.FiveMeter
import PinwheelWitness.FiveClassification
import PinwheelWitness.Feedback

/-! Count on any one execution, retaining all five alternatives.
The other counter can be held constant. -/
namespace Pinwheel.Collective.Five

open Colors Feedback

variable {n d : Nat} {f : SetOf n → Bool} {x : SetOf n}
variable {h : SetOf n → Op} {p : SetOf n → Fee} {b : Int}

theorem reversibleLaw (hh : Reversible h) :
    Program h p ↔ Profile (totalE p) := by
  exact law Index.all_maps hh

theorem twoPrices (hh : Reversible h) (low : f x = false) (step : 0 < d)
    (fees : Fees p f b d) : Program h p ↔ Two f := by
  rw [reversibleLaw hh,profileFees low fees,twoMasksOnly low step]

theorem onC (hh : Reversible h) (r : SetOf n → Nat) : Count h false r := by
  exact countC Index.all_maps hh r

theorem onE (hh : Reversible h) (low : f x = false) (step : 0 < d) :
    Count h true (fun y => if f y then d else 0) ↔ Two f := by
  rw [countE Index.all_maps hh low,twoMasksOnly low (by omega : 0 < 5*d)]

end Pinwheel.Collective.Five
