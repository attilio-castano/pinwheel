import Pinwheel.Collective.Hardware
import Pinwheel.Collective.Playback

/-! Check a fixed synchronous network of four depth-two packages.
Reconstruct the low UO nibbles on the fourth port using only the
quad control pins. The harness supplies one host sample per chip
and wires a pre-edge snapshot of their public drives. -/
namespace Pinwheel.Collective.Quad

open Program.StreamingReady
open Pinwheel.Hardware Pinwheel.Hardware.StreamingReady Initialization
open Comparison.Board

structure Harness where
  device : Port → Device
  wire : (Port → Pins) → Sample → Sample

variable (b : Harness)

def initial : States := four fun p => Loader.seed (upload (b.device p))

def boot (startup : Packages) : Packages :=
  four fun p => Playback.boot (b.device p).image (startup.get p)

def coupled (s : States) (h : Sample) := b.wire (fun p => (s.get p).core.pins) h

def publicPins (q : Packages) (h : Sample) := b.wire (fun p => PublicPins.drive (q.get p)) h

def next (s : States) (io : Sample) :=
  four fun p => (s.get p).step (b.device p).image.program false (io.get p)

def clock (q : Packages) (io : Sample) :=
  four fun p => PublicPins.step (q.get p) (io.get p)

def shift (pin : Session.Pins) (out : BitVec 208) (word : BitVec 4) :=
  if !pin.csn && pin.sck then out.extractLsb' 0 204 ++ word else out

structure Result where
  state : States
  packet : BitVec 208
  valid : Bool

def replay (s : States) : List Sample → BitVec 208 → Result
  | [], out => ⟨s, out, true⟩
  | h :: hs, out =>
    let io := coupled b s h
    let data := s.gate.host.miso (s.gate.hostInput false io.gate)
    let after := replay (next b s io) hs (shift io.gate out data)
    {after with valid := (all fun p => Playback.legal (s.get p) (io.get p)) && after.valid}

def run (q : Packages) : List Sample → BitVec 208 → Packages × BitVec 208
  | [], out => (q, out)
  | h :: hs, out =>
    let io := publicPins b q h
    let data := readData q.gate io.gate
    run (clock q io) hs (shift io.gate out data)

def Represents (q : Packages) (s : States) : Prop :=
  ∀ p, Playback.Represents (b.device p).image (q.get p) (s.get p)

variable {b} {q : Packages} {s : States} {io : Sample}

theorem ready (installed : ∀ p, Playback.installed (b.device p).image) (startup : Packages) :
    Represents b (boot b startup) (initial b) := by
  intro p
  rw [initial, boot, get_four, get_four]
  exact (Playback.faithful _ _ [] (installed p) rfl).2

private theorem primary (same : Represents b q s) (h : Sample) :
    publicPins b q h = coupled b s h := by
  have eq : (fun p => PublicPins.drive (q.get p)) = fun p => (s.get p).core.pins := by
    funext p
    rw [(same p).1, PublicPins.drive_eq]
  rw [publicPins, coupled, eq]

private theorem runtime (ok : all fun p => Playback.legal (s.get p) (io.get p)) (p : Port) :
    Session.RuntimeInput (s.get p) (io.get p) := by
  have legal := each ok p
  simp only [Playback.legal, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at legal
  exact ⟨legal.1.1.1, legal.1.1.2, legal.1.2, legal.2⟩

private theorem pair (same : Represents b q s)
    (ok : all fun p => Playback.legal (s.get p) (io.get p)) :
    Represents b (clock q io) (next b s io) ∧
    readData q.gate io.gate = s.gate.host.miso (s.gate.hostInput false io.gate) := by
  constructor
  · intro p
    rw [clock, next, get_four, get_four]
    obtain ⟨matchAt, structurally⟩ := same p
    refine ⟨?_, Session.State.step_structural _ _ _ _ structurally⟩
    rw [matchAt, PublicPins.step_eq]
    exact SessionCorrespondence.step_correct _ _ _ (by decide) (runtime ok p) structurally
  · change readData (q.get .gate) _ = _
    rw [(same .gate).1]
    exact readData_eq _ _ _ (runtime ok .gate) (same .gate).2

theorem transfer (same : Represents b q s) {hs : List Sample} {out : BitVec 208}
    (ok : (replay b s hs out).valid) :
    Represents b (run b q hs out).1 (replay b s hs out).state ∧
    (run b q hs out).2 = (replay b s hs out).packet := by
  induction hs generalizing q s out
  · exact ⟨same, rfl⟩
  rename_i h hs ih
  simp only [replay, Bool.and_eq_true] at ok
  obtain ⟨nextMatch, data⟩ := pair same ok.1
  simp only [run, primary same, data, replay]
  exact ih nextMatch ok.2

/-- The first segment ends with the packet of interest. The second
includes ACK and RELEASE. These are consecutive pin sequences. -/
structure Script where
  first : List Sample
  close : List Sample

def check (b : Harness) (script : Script) (reply : BitVec 208) : Bool :=
  let x := replay b (initial b) script.first 0
  let y := replay b x.state script.close 0
  (all fun p => Playback.installed (b.device p).image) && x.valid && x.packet == reply &&
  y.valid && quiet y.state && (all fun p => silent (y.state.get p))

def Returns (b : Harness) (script : Script) (reply : BitVec 208) (startup : Packages) : Prop :=
  let x := run b (boot b startup) script.first 0
  let y := run b x.1 script.close 0
  x.2 = reply ∧ ∃ s, Represents b y.1 s ∧ quiet s ∧ ∀ p, silent (s.get p)

theorem verified {script : Script} {reply : BitVec 208}
    (good : check b script reply) (startup : Packages) : Returns b script reply startup := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, and_assoc] at good
  obtain ⟨load, pre, data, post, closed, clear⟩ := good
  have init := ready (b := b) (each load) startup
  obtain ⟨middle, bits⟩ := transfer init pre
  exact ⟨bits.trans data, _, (transfer middle post).1, closed, each clear⟩

end Pinwheel.Collective.Quad
