import Pinwheel.Collective.Hardware
import PinwheelWitness.ComparisonRuns

/-! Responses on UO[3:0] of the reader, from arbitrary initial
registers. These are sampled, synchronous digital statements. -/
namespace Pinwheel.Collective.Comparison
open Program.StreamingReady
open Pipeline

namespace Board

def Returns (lt eq : Bool) (x y : BitVec 8) (startup : Packages) (b : Bool) : Prop :=
  readback lt eq x y startup = reply b ∧
  (readback lt eq x y startup)[112] = b ∧ crc (readback lt eq x y startup) = 0 ∧
  ∃ s, Represents lt eq (publicRun (launched lt eq x y startup) (afterGO x y)) s ∧
    quiet s ∧ ∀ p, silent (s.get p)

private theorem returns {lt eq b : Bool} {x y : BitVec 8} (v : Checked lt eq x y)
    (startup : Packages) (expected : compareBits lt eq (byte x) (byte y) = b) :
    Returns lt eq x y startup b := by
  subst b
  exact ⟨delivered v startup, (publicBit v startup).1, (publicBit v startup).2, closed v startup⟩

theorem three_results (startup : Packages) :
    Returns true false 128 127 startup false ∧
    Returns false true 165 165 startup true ∧
    Returns true true 127 128 startup true := by
  exact ⟨returns greater startup (by decide +kernel), returns tied startup (by decide +kernel),
    returns smaller startup (by decide +kernel)⟩

end Board
end Pinwheel.Collective.Comparison
