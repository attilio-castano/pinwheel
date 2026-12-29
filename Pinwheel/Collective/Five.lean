import Pinwheel.Collective.Playback
import Pinwheel.Program.StreamingEthernetCore
import Pinwheel.Program.StreamingEthernetFrame

/-! A new SNI transmit image at five core clocks per bit. The PHY
period is a premise of this script. The engine listens to TX_CLK
during alignment and then free-runs through the whole payload. -/
namespace Pinwheel.Collective.Five

open Pinwheel.Program.StreamingReady
open Pinwheel.Program.StreamingEthernetCore (txPins idlePins highGuard lowGuard goGuard)
open Pinwheel.Program.StreamingEthernetFrame (frameBits frameWords)
open Pinwheel.Program.Streaming.BootPins (request transaction requestPins idlePin readPins)
open Pinwheel.Hardware Pinwheel.Hardware.StreamingReady

def delay : Cell :=
  { lowDuration := 2, highDuration := 2, lowPins := idlePins, highPins := idlePins }

def data : Cell :=
  { lowDuration := 1, highDuration := 1, lowPins := txPins false,
    highPins := txPins false, transmit := true }

def source : List Instruction :=
  [.driveWait idlePins goGuard, .driveWait idlePins highGuard, .driveWait idlePins lowGuard,
   .driveWait idlePins highGuard, .pulse delay, .stream data none, .halt]

theorem supported : Supported source := by
  decide +kernel

def image : Compiled source idlePins := ⟨source.map encode, supported, rfl⟩

theorem words : image.words =
    [11258999081009156, 5629499546796036, 1125899919425540, 5629499546796036,
     817893392, 18065917961, 2] := by
  decide +kernel

def start := transaction (request 3 8 (1#16 ++ (576#16 ++ 0#96)))

def exchange (word : Nat) :=
  let packet := request 10 (BitVec.ofNat 16 (9 + word))
    (65537#32 ++ (BitVec.ofNat 16 (64*word) ++ (0#16 ++ frameWords[word]?.getD 0)))
  requestPins packet ++ List.replicate 53 (idlePin 0) ++ readPins 0

def release := transaction (request 4 18 (65537#32 ++ 0#96))
def idle (n : Nat) := List.replicate n (idlePin 0)

def stimulus (width arm first : Nat) (inputs : List Session.Pins) :=
  inputs.zipIdx.map fun (pin, k) =>
    let clk := if (first + k) % 5 < width then 1 else 0
    {pin with rawInputs := BitVec.ofNat 2 (arm + clk)}

/-- Preload 64 bits over 493 edges, then assert ARM on a rising
clock. All time indices in the following segment start at ARM. -/
def script (width : Nat) :=
  let initial := stimulus width 0 2 (start ++ exchange 0)
  let refills := (List.range 8).flatMap fun k => exchange (k+1) ++ idle 72
  initial ++ stimulus width 2 0 (idle 138 ++ refills ++ idle 205 ++ release)

/-- Pre-edge observation at tick 22 + 5i begins the group for bit i.
The nominal PHY sample is group index 3. -/
def group (b : Bool) : List Pins :=
  [txPins false, txPins b, txPins b, txPins b, txPins b]

def wire :=
  List.replicate 22 idlePins ++ frameBits.flatMap group ++
    [txPins false] ++ List.replicate 246 idlePins

def released (s : Session.State 1) :=
  s.core.phase == .free && s.core.generation == 1 && s.core.transfer == 1 &&
  s.host.phase == 0 && !s.host.active && !s.host.ready && s.host.code == 0

def passes (result : Playback.Result) :=
  Playback.installed image && result.runtime && released result.final &&
    (result.drives.drop 493 == wire)

def check (width : Nat) := passes (Playback.replay image (script width))

def trace (startup : Package.State 1) (width : Nat) :=
  (PublicPins.driveTrace (Playback.boot image startup) (script width)).drop 493

def Works (startup : Package.State 1) (pins : List Session.Pins) : Prop :=
  (PublicPins.driveTrace (Playback.boot image startup) pins).drop 493 = wire ∧
  ∃ s, Playback.Represents image (pins.foldl PublicPins.step (Playback.boot image startup)) s ∧
    s.core.phase = .free ∧ s.core.generation = 1 ∧ s.core.transfer = 1 ∧
    s.host.code = 0 ∧ s.host.ready = false

def Complete (startup : Package.State 1) (width : Nat) : Prop := Works startup (script width)

theorem checked_run (startup : Package.State 1) (pins : List Session.Pins)
    (v : passes (Playback.replay image pins)) : Works startup pins := by
  simp only [passes, Bool.and_eq_true, beq_iff_eq] at v
  obtain ⟨⟨⟨cold, valid⟩, done⟩, outputs⟩ := v
  obtain ⟨drives, ends⟩ := Playback.faithful image startup pins cold valid
  refine ⟨?_, _, ends, ?_⟩
  · exact (congrArg (List.drop 493) drives).trans outputs
  simp only [released, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at done
  grind

theorem complete (startup : Package.State 1) {width : Nat} (v : check width) :
    Complete startup width := checked_run startup _ v

private theorem bitAt (xs : List Bool) (i : Nat) (inside : i < xs.length)
    (j : Fin 4) (tail : List Pins) :
    (xs.flatMap group ++ tail)[1 + 5*i + j.val]? =
      some (txPins (xs[i]?.getD false)) := by
  induction xs generalizing i
  · simp at inside
  rename_i x xs ih
  cases i
  · have atFront : ∀ j : Fin 4, (group x)[1 + j.val]? = some (txPins x) := by
      cases x <;> decide +kernel
    simp only [List.flatMap_cons, List.append_assoc, Nat.mul_zero, Nat.add_zero]
    rw [List.getElem?_append_left (by simp [group]; omega), atFront]
    rfl
  rename_i n
  rw [List.flatMap_cons, List.append_assoc, List.getElem?_append_right (by simp [group]; omega)]
  rw [show 1 + 5*(n+1) + j.val - (group x).length = 1 + 5*n + j.val by simp [group]; omega]
  exact ih n (by simpa using inside)

/-- All four drive observations around every nominal sampling rise
are identical, including pre- and post-edge at that rise. -/
theorem aperture (startup : Package.State 1) {width : Nat} (v : check width)
    (i : Fin 576) (j : Fin 4) :
    (trace startup width)[23 + 5*i.val + j.val]? =
      some (txPins (frameBits[i.val]?.getD false)) := by
  rw [show trace startup width = wire from (complete startup v).1]
  unfold wire
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp; omega)]
  rw [List.length_replicate, show 23 + 5*i.val + j.val - 22 = 1 + 5*i.val + j.val by omega]
  exact bitAt _ _ (by rw [Program.StreamingEthernetFrame.frame_bits_count]; exact i.isLt) j _

end Pinwheel.Collective.Five
