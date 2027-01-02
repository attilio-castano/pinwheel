import Pinwheel.Program.StreamingReady

/-! Sample two pulled-up lines using only pre-edge drive enables.
The caller must establish that every enabled output drives low. -/
namespace Pinwheel.Collective.Bank

open Program.StreamingReady

structure Tap (ι : Type) where
  chip : ι
  pin : Fin 3
  delay : Nat := 0

abbrev Line (ι : Type) := List (Tap ι)

structure Pair (ι : Type) where
  x : Line ι
  y : Line ι

variable {ι : Type}

def high (get : Nat → ι → Pins) (xs : Line ι) : Bool :=
  xs.all fun tap => !(get tap.delay tap.chip).enabled.getLsbD tap.pin.val

def sample (w : Pair ι) (get : Nat → ι → Pins) : BitVec 2 :=
  BitVec.ofNat 2 ((high get w.x).toNat + 2*(high get w.y).toNat)

end Pinwheel.Collective.Bank
