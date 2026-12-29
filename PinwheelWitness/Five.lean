import Pinwheel.Collective.SerialFrame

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

set_option maxRecDepth 50000 in
private theorem samples : (actual == mask) = true := by
  decide +kernel

theorem flexible (startup : Package.State 1) (raw : Nat → BitVec 2) :
    Works startup (varied raw) := vary_inputs startup checked.1 (beq_iff_eq.mp samples) raw

set_option maxRecDepth 50000 in
/-- Conditional delivery including the disabled rises, quantified over
starting registers, raw inputs and the external timing box. -/
theorem serial (startup : Package.State 1) (raw : Nat → BitVec 2)
    (p : Serial.Start) (io : Serial.Observed p raw) (c o j d : Nat)
    (time : c + o + j + 579*d ≤ 9879) :
    Serial.Delivered startup raw p c o j d := by
  apply Serial.deliver startup raw checked.1 (flexible startup raw) _ p io c o j d time
  decide +kernel

end Pinwheel.Collective.Five
