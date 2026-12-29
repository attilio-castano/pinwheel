import Pinwheel.Collective.Dependencies
import Pinwheel.Collective.Five

/-! Separate what the transmitter needs to observe from what the PHY
must receive. Seven individual TX_CLK levels and an ARM condition are
sufficient for the full fixed quad script. -/
namespace Pinwheel.Collective.Five
open Pinwheel.Hardware.StreamingReady
open Pinwheel.Program.StreamingReady
open Playback

def mask : List Mask :=
  List.replicate 90 0 ++ List.replicate 404 2 ++
    [0,1,1,1,1,0,1,0,1,1] ++ List.replicate 3137 0

def actual := required image.program (Loader.seed (upload image)) (script 1)

def varied (fresh : Nat → Mask) := vary (script 1) mask fresh

private theorem same (u v : Result) (x y : Mask) (eq : v = u.sampled x y)
    (ok : passes u) : passes v := by
  subst v
  exact ok

theorem vary_inputs (startup : Package.State 1) (run : check 1)
    (known : actual = mask) (fresh : Nat → Mask) : Works startup (varied fresh) := by

  apply checked_run
  have valid : (replay image (script 1)).runtime := by
    simp only [check, passes, Bool.and_eq_true] at run
    exact run.1.1.2
  have changed : ∃ x y, replay image (varied fresh) = (replay image (script 1)).sampled x y := by
    rw [varied, ← known]
    exact unchanged _ _ _ valid
  obtain ⟨x,y,changed⟩ := changed
  exact same _ _ x y changed run

end Pinwheel.Collective.Five
