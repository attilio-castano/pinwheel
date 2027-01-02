import Pinwheel.Collective.SevenRelease
import Pinwheel.Collective.SevenAperture

/-! The shortest pulse. Both versions take the same
input via START count 0 or 1. The sole program difference is the
wait budget. Compare raw histories up to one common contact. -/
namespace Pinwheel.Collective.Seven.Aperture

open Program.StreamingReady
open Machine (Setup Port actual ahead tick fill)
open Record (Log Net Votes Voter)

variable {m x d : Bool} {k n : Nat} {s : State 1} {r : Record.State Bool}
  {h : Log Bool} {i j : Voter} {b : Votes}

def vote : Instruction := .stream {highPins := {enabled := 1}} none

def ask (bounded : Bool) : Instruction :=
  .driveWait {} {mask := 3, limit := if bounded then .misses 3 else .unbounded}

def image (m : Bool) : Program :=
  ⟨((Vector.replicate 64 .halt).set 0 vote).set 1 (ask m), 2, {}⟩

def count (x : Bool) : BitVec 16 := if x then 1 else 0

def elector (m x : Bool) : Port 1 Bool :=
  ⟨image m, count x, fun k => decide (k = 1)⟩

def fabric (m : Bool) : Setup 1 Bool where
  image _ _ := image m
  count _ x := count x
  tap _ k := decide (k = 1)
  writes i w := bank i = w
  pull _ _ pins _ := pins.enabled[0]
  decode _ _ s := s.phase == .completed

def contact (r : Record.State Bool) := r false && r true

def canonical (d : Bool) : BitVec 2 := if d then 0 else 3

def marker (d : Bool) (k : Nat) := k == 4 && d

def ref (m x d : Bool) : Nat → State 1
  | 0 => ahead 1 (image m) (count x) []
  | k+1 => tick (image m) (ref m x d k) (canonical (marker d k))

theorem images : encode vote = 0x10000001#64 ∧
    encode (ask true) = 0x10c000000000004#64 ∧
    encode (ask false) = 0x0c000000000004#64 ∧ encode .halt = 2#64 := by
  decide +kernel

def Expect (m x d : Bool) (k : Nat) (s : State 1) : Prop :=
  (s.current = .halt ∨ s.current = vote ∨ s.current = ask m) ∧
  s.pins = (if k = 2 ∧ x then {enabled := 1} else {}) ∧
  (8 ≤ k →
    s.phase = (if d then .completed else if m then .fault else .waiting) ∧
    s.current = ask m)

instance (m x d k s) : Decidable (Expect m x d k s) := by
  unfold Expect
  infer_instance

theorem first_nine :
    ∀ m x d, ∀ k : Fin 9, Expect m x d k.val (ref m x d k.val) := by
  decide +kernel

end Pinwheel.Collective.Seven.Aperture
