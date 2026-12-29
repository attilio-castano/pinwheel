import Pinwheel.Collective.Check
import Pinwheel.Hardware.StreamingReady.PublicPins
import Pinwheel.Hardware.StreamingReady.LoaderBoot

/-! Connect four instances of the typed package through the canonical
pad descriptions. Power-up states need not agree. -/
namespace Pinwheel.Collective.Comparison
open Program.StreamingReady
open Pipeline

namespace Board

open Pinwheel.Hardware Pinwheel.Hardware.StreamingReady
open Initialization

abbrev Packages := Four (Package.State 1)

def boot (lt eq : Bool) (initial : Packages) : Packages :=
  four fun p => (initial.get p).run (Package.Components.typed 1)
    (SessionCorrespondence.pins BootPins.coldPin ::
      (upload (device lt eq p)).map SessionCorrespondence.pins)

def publicInputs (pkgs : Packages) (h : Sample) : Sample :=
  connect (fun p => PublicPins.drive (pkgs.get p)) h

def publicStep (pkgs : Packages) (h : Sample) : Packages :=
  let io := publicInputs pkgs h
  four fun p => PublicPins.step (pkgs.get p) (io.get p)

def publicRun (pkgs : Packages) (stimuli : List Sample) :=
  stimuli.foldl publicStep pkgs

def Represents (lt eq : Bool) (pkgs : Packages) (s : States) : Prop :=
  ∀ p, pkgs.get p =
      SessionCorrespondence.values (compiledImage (device lt eq p).image) (s.get p) ∧
    (s.get p).core.Structural

variable {lt eq : Bool} {s : States} {h : Sample} {hs : List Sample} {pkgs : Packages}

theorem booted (fromCold : ∀ p, installed (device lt eq p))
    (startup : Packages) : Represents lt eq (boot lt eq startup) (initial lt eq) := by
  intro p
  have verified := fromCold p
  simp only [installed, Bool.and_eq_true] at verified
  have tiedLow : ∀ i ∈ upload (device lt eq p), i.rawInputs = 0 :=
    fun i mem => beq_iff_eq.mp (List.all_eq_true.mp verified.1 _ mem)
  have init := LoaderBoot.initialized (device lt eq p).image (upload (device lt eq p)) tiedLow
    (Program.Streaming.BootPins.check_sound _ _ _ _ _ _ verified.2) (startup.get p)
  rw [boot, get_four, initial, get_four]
  exact ⟨init.package, init.structural⟩

theorem Represents.inputs (same : Represents lt eq pkgs s) (h : Sample) :
    publicInputs pkgs h = supplied s h := by
  have pad : (fun p => PublicPins.drive (pkgs.get p)) = fun p => (s.get p).core.pins := by
    funext p
    rw [(same p).1, PublicPins.drive_eq]
  rw [publicInputs, supplied, pad]

theorem Represents.next (same : Represents lt eq pkgs s) (ok : valid s h) :
    Represents lt eq (publicStep pkgs h) (advance lt eq s h) := by
  intro p
  simp only [publicStep, advance, get_four, same.inputs]
  obtain ⟨matchAt, structurally⟩ := same p
  refine ⟨?_, Session.State.step_structural _ _ _ _ structurally⟩
  rw [matchAt, PublicPins.step_eq]
  exact SessionCorrespondence.step_correct _ _ _ (by decide) (legitimate ok p) structurally

theorem Represents.many (same : Represents lt eq pkgs s) (ok : (scan lt eq running s hs).2) :
    Represents lt eq (publicRun pkgs hs) (run lt eq s hs) := by
  induction hs generalizing s pkgs
  · exact same
  rename_i h hs ih
  simp only [scan, Bool.and_eq_true] at ok
  exact ih (same.next ok.1.1) ok.2

theorem scan_append (lt eq running : Bool) (s : States) (a b : List Sample) :
    (scan lt eq running s (a ++ b)).2 =
    ((scan lt eq running s a).2 && (scan lt eq running (run lt eq s a) b).2) := by
  induction a generalizing s
  · simp [scan, run]
  rename_i h a ih
  simp only [List.cons_append, scan, ih, Bool.and_assoc, run, List.foldl_cons]

def readData (chip : Package.State 1) (i : Session.Pins) : BitVec 4 :=
  let output := (TinyWiring.canonical 1).observe (Wiring.canonical 1)
    (Package.Components.typed 1) chip (PublicPins.embed i)
  (output .uo).extractLsb' 0 4

private theorem padLow (i : Session.Pins) (on : i.initialize = false)
    (out : Values Package.Output) :
    ((TinyWiring.canonical 1).pads (PublicPins.embed i) out .uo).extractLsb' 0 4 =
    out .miso := by
  have active : TinyWiring.active.eval (TinyWiring.inputs (PublicPins.embed i) out)
      TinyWiring.registers = 1 := by
    change (1#1 &&& BitVec.ofBool (!i.initialize)) = 1
    simp [on]
  change ((TinyWiring.canonicalOutput .uo).eval
    (TinyWiring.inputs (PublicPins.embed i) out) TinyWiring.registers).extractLsb' 0 4 = _
  rw [TinyWiring.canonicalOutput, Expr.eval, if_pos active]
  change (0#2 ++ (out .busy ++ (out .ready ++ out .miso))).extractLsb' 0 4 = out .miso
  have low : ∀ x y : BitVec 1, ∀ z : BitVec 4,
      (0#2 ++ (x ++ (y ++ z))).extractLsb' 0 4 = z := by decide +kernel
  exact low _ _ _

theorem readData_eq {p : Program} (image : SourceRefinement.Image p)
    (st : Session.State 1) (pin : Session.Pins) (runtime : Session.RuntimeInput st pin)
    (structural : st.core.Structural) :
    readData (SessionCorrespondence.values image st) pin = st.host.miso (st.hostInput false pin) := by
  have wiring : Wiring.Certificate 1 (Wiring.canonical 1) := by constructor <;> intros <;> rfl
  unfold readData TinyWiring.Description.observe
  dsimp only
  rw [PublicPins.engine_embed, padLow pin runtime.1, wiring.observe_eq]
  exact SessionCorrespondence.outputs_correct _ _ pin (by decide) runtime structural .miso

theorem Represents.answer (same : Represents lt eq pkgs s) (ok : valid s h) (p : Port) :
    let i := (supplied s h).get p
    readData (pkgs.get p) i = (s.get p).host.miso ((s.get p).hostInput false i) := by
  rw [(same p).1]
  exact readData_eq _ _ _ (legitimate ok p) (same p).2

/-- Shift the reader's low four UO pins on high host samples. Keeping the
last 52 nibbles discards anything present while writing the request. -/
def publicPacket : Packages → List Sample → BitVec 208 → BitVec 208
  | _, [], out => out
  | pkgs, h :: hs, out =>
    let i := (publicInputs pkgs h).gate
    let word := if !i.csn && i.sck
      then out.extractLsb' 0 204 ++ readData pkgs.gate i else out
    publicPacket (publicStep pkgs h) hs word

theorem Represents.shift (same : Represents lt eq pkgs s) (ok : (scan lt eq running s hs).2)
    (out : BitVec 208) : publicPacket pkgs hs out = packet lt eq s hs out := by
  induction hs generalizing pkgs s out
  · rfl
  rename_i h hs ih
  simp only [scan, Bool.and_eq_true] at ok
  have eqData : readData pkgs.gate (supplied s h).gate =
      s.gate.host.miso (s.gate.hostInput false (supplied s h).gate) := same.answer ok.1.1 .gate
  simp only [publicPacket, packet, same.inputs, eqData]
  exact ih (same.next ok.1.1) ok.2 _

variable {x y : BitVec 8}

def launched (lt eq : Bool) (x y : BitVec 8) (startup : Packages) :=
  publicRun (boot lt eq startup) (before x y)

theorem joined (v : Checked lt eq x y) (startup : Packages) :
    Represents lt eq (launched lt eq x y startup) (launchState lt eq x y) := by
  exact (booted v.boot startup).many v.pre

/-- Simultaneous correspondence at every cut of the trace, including
the times mentioned in the general comparison theorem. -/
theorem operating (v : Checked lt eq x y) (startup : Packages) {k : Nat}
    (bound : k ≤ (afterGO x y).length) :
    Represents lt eq (publicRun (launched lt eq x y startup) ((afterGO x y).take k))
      (trace lt eq (launchState lt eq x y) (afterGO x y) k) := by
  have validAll := v.post.1
  rw [← List.take_append_drop k (afterGO x y), scan_append, Bool.and_eq_true] at validAll
  rw [prefix_eq _ _ _ _ bound]
  exact (joined v startup).many validAll.1

def readback (lt eq : Bool) (x y : BitVec 8) (startup : Packages) :=
  let pkgs := publicRun (launched lt eq x y startup) ((opening x y).drop 337)
  publicPacket pkgs retrieval 0

theorem delivered (v : Checked lt eq x y) (startup : Packages) :
    readback lt eq x y startup = reply (compareBits lt eq (byte x) (byte y)) := by
  have validAll := v.post.1
  rw [afterGO, List.append_assoc, scan_append, Bool.and_eq_true] at validAll
  have ready := (joined v startup).many validAll.1
  have rest := validAll.2
  rw [scan_append, Bool.and_eq_true] at rest
  exact (ready.shift rest.1 0).trans v.response

theorem closed (v : Checked lt eq x y) (startup : Packages) :
    ∃ s, Represents lt eq (publicRun (launched lt eq x y startup) (afterGO x y)) s ∧
      quiet s ∧ ∀ p, silent (s.get p) := by
  exact ⟨_, (joined v startup).many v.post.1, v.post.2, v.released⟩

theorem publicBit (v : Checked lt eq x y) (startup : Packages) :
    (readback lt eq x y startup)[112] = compareBits lt eq (byte x) (byte y) ∧
    crc (readback lt eq x y startup) = 0 := by
  rw [delivered v startup]
  cases compareBits lt eq (byte x) (byte y)
  all_goals decide +kernel

end Board
end Pinwheel.Collective.Comparison
