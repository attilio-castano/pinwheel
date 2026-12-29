import Pinwheel.Collective.Five

/-! Cold-to-release witnesses for both sampled SNI clock widths. -/
namespace Pinwheel.Collective.Five
open Pinwheel.Hardware.StreamingReady
open Pinwheel.Program.StreamingEthernetCore (txPins)
open Pinwheel.Program.StreamingEthernetFrame (frameBits)

set_option maxRecDepth 50000 in
private theorem checked : check 1 ∧ check 2 := by
  decide +kernel

theorem transmit (startup : Package.State 1) {width : Nat} (legal : width = 1 ∨ width = 2) :
    Complete startup width ∧
    ∀ (i : Fin 576) (j : Fin 4), (trace startup width)[23 + 5*i.val + j.val]? =
        some (txPins (frameBits[i.val]?.getD false)) := by
  have v : check width := by
    rcases legal with rfl | rfl
    · exact checked.1
    · exact checked.2
  exact ⟨complete startup v, aperture startup v⟩

end Pinwheel.Collective.Five
