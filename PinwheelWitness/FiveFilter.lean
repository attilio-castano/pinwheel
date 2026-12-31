import Pinwheel.Collective.FiveMasked
import PinwheelWitness.FiveGenerate

/-! Check which comparisons may be used on the fixed price machine. -/
namespace Pinwheel.Collective.Five

def transitions (p : Machine) (i j : Nat) :=
  let flags (s t : Bool) := (decide (live p i j s t)).toNat +
    8*(decide (tight p i j s t)).toNat
  flags false false + 2*flags false true + 4*flags true true

elab "five_filter%" : term => do
  let pairs := Array.ofFn (n := 4096) fun k =>
    transitions machine (k.val/64) (k.val%64)
  return Lean.mkRawNatLit (Feedback.OrderPrice.pack 6 pairs)

set_option maxHeartbeats 5000000 in
def flags : Filter := ⟨five_filter%⟩

local instance (p : Machine) (f : Filter) (i j : Nat) (s t : Bool) :
    Decidable (Filter.keeps p f i j s t) := by
  unfold Filter.keeps
  infer_instance

set_option maxRecDepth 50000 in
theorem covers : Filter.Covers machine flags := by
  unfold Filter.Covers
  decide +kernel

end Pinwheel.Collective.Five
