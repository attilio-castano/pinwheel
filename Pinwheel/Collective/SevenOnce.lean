import Pinwheel.Collective.SevenReuse
import Pinwheel.Program.StreamingReadyCompile

/-! One output connected to one input with a pull-up. Keep the other
input high. Swapping two rows changes whether the program can tell
that it has been run before. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady

namespace Once

def wait : Instruction :=
  .driveWait {} {mask := 1, limit := .misses 0}

def skip : Instruction := .stream {} none

/-- Both images have one stream as required by the assembler.
The START count is zero. The stream takes just its fetch clock. -/
def image (later : Bool) : Program :=
  {memory := ((Vector.replicate 64 .halt).set 0 (if later then skip else wait)).set 1
      (if later then wait else skip)
   lengthMinusOne := 2
   idle := {enabled := 1}}

def loop (later : Bool) : Circuit Unit :=
  {program := fun _ => image later
   count := fun _ => 0
   wire := fun _ v _ => if (v ()).enabled[0] then 2 else 3}

def initial := @Circuit.cold Unit 1

def finish (later : Bool) := (loop later).run initial 5 ()

def next (later : Bool) (_ : Unit) :=
  step (image later) (release 1 1 ((loop later).raw initial 5 ())) (finish later)

def repeatAt (later : Bool) := (loop later).run (next later) 5 ()

theorem rows : encode wait = 0x0044000000000004#64 ∧ encode skip = 1 ∧ encode .halt = 2 := by
  decide +kernel

theorem before : (finish false).phase = .fault ∧ (finish true).phase = .completed := by
  decide +kernel

theorem drained : ∀ later, Ready (finish later) 1 1 := by
  unfold Ready
  decide +kernel

theorem available (later) : ∀ i, Free (next later i) := by
  intro i
  have h := (drained later).next (image later) ((loop later).raw initial 5 ()) []
  exact h.available.mpr (by decide)

theorem after : (repeatAt false).phase = .completed ∧ (repeatAt true).phase = .completed := by
  decide +kernel

theorem contrast : ∀ later, (loop later).raw initial 0 () = 3 ∧
    (loop later).raw (next later) 0 () = 2 ∧ (loop later).raw initial 1 () = 2 := by
  decide +kernel

theorem insensitive (s : Unit → State 1) (ok : ∀ i, Free (s i)) :
    ∀ t, 3 ≤ t → (loop true).EqualAt s t := by
  apply ((loop true).restart ok).mp
  exact fun _ => rfl

theorem paid : ∀ later, Ready (repeatAt later) 1 2 := by
  unfold Ready
  decide +kernel

end Once

end Pinwheel.Collective.Seven.Machine
