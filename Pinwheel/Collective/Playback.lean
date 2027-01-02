import Pinwheel.Hardware.StreamingReady.PublicPins
import Pinwheel.Hardware.StreamingReady.LoaderBoot

/-! Check an installed depth-two device from raw quad pins. The
source traversal computes the complete output drive history and the
final state under the same commands. A separate lemma transfers both
to the typed package, from arbitrary power-up registers. -/
namespace Pinwheel.Collective.Playback

open Pinwheel.Program.StreamingReady
open Pinwheel.Hardware Pinwheel.Hardware.StreamingReady Initialization

structure Result where
  final : Session.State 1
  runtime : Bool
  drives : List Pins

def legal (s : Session.State 1) (i : Session.Pins) :=
  let c := (s.command i).runtime
  !c.initialize && c.command != 15 && c.command != 1 && c.command != 2

def scan (p : Program) (s : Session.State 1) : List Session.Pins → Result
  | [] => ⟨s, true, [s.core.pins]⟩
  | i :: rest =>
    let after := scan p (s.step p false i) rest
    ⟨after.final, legal s i && after.runtime, s.core.pins :: after.drives⟩

variable {source : List Instruction} {idle : Pins}
variable (image : Compiled source idle) (startup : Package.State 1)

def upload := BootPins.compiled image 0

def boot := startup.run (Package.Components.typed 1)
  (SessionCorrespondence.pins BootPins.coldPin :: (upload image).map SessionCorrespondence.pins)

def installed :=
  ((upload image).all fun pin => pin.rawInputs == 0) &&
    Program.Streaming.BootPins.check image.words idle BootPins.initialControl 0 false (upload image)

def replay (pins : List Session.Pins) :=
  scan image.program (Loader.seed (upload image)) pins

def Represents (chip : Package.State 1) (s : Session.State 1) : Prop :=
  chip = SessionCorrespondence.values (compiledImage image) s ∧ s.core.Structural

private theorem traverse (pins : List Session.Pins) (chip : Package.State 1) (s : Session.State 1)
    (same : Represents image chip s) (ok : (scan image.program s pins).runtime) :
    PublicPins.driveTrace chip pins = (scan image.program s pins).drives ∧
    Represents image (pins.foldl PublicPins.step chip) (scan image.program s pins).final := by
  induction pins generalizing chip s
  · refine ⟨?_, same⟩
    simp [PublicPins.driveTrace, scan, same.1, PublicPins.drive_eq]
  rename_i i pins ih
  simp only [scan, Bool.and_eq_true] at ok
  have valid : Session.RuntimeInput s i := by
    have h := ok.1
    simp only [legal, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have next : Represents image (PublicPins.step chip i) (s.step image.program false i) := by
    refine ⟨?_, Session.State.step_structural _ _ _ _ same.2⟩
    rw [same.1, PublicPins.step_eq]
    exact SessionCorrespondence.step_correct _ _ _ (by decide) valid same.2
  obtain ⟨drives, last⟩ := ih _ _ next ok.2
  refine ⟨?_, last⟩
  rw [PublicPins.driveTrace, drives, same.1, PublicPins.drive_eq, scan]

theorem faithful (pins : List Session.Pins) (init : installed image)
    (ok : (replay image pins).runtime) :
    PublicPins.driveTrace (boot image startup) pins = (replay image pins).drives ∧
    Represents image (pins.foldl PublicPins.step (boot image startup)) (replay image pins).final := by
  refine traverse image pins _ _ ?_ ok
  simp only [installed, Bool.and_eq_true] at init
  have tied : ∀ pin ∈ upload image, pin.rawInputs = 0 :=
    fun pin mem => beq_iff_eq.mp (List.all_eq_true.mp init.1 _ mem)
  have start := LoaderBoot.initialized image _ tied
    (Program.Streaming.BootPins.check_sound _ _ _ _ _ _ init.2) startup
  exact ⟨start.package, start.structural⟩

end Pinwheel.Collective.Playback
