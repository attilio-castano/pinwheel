import Lean
import Pinwheel.Collective.RateAtlas

/-! Reduce all witness edges in the kernel including the packed
successors, their correspondence to actual unordered images and
the increase in both charges. The synthesizer supplies only data. -/
namespace Pinwheel.Collective.Feedback.Rate

open Index

elab "rate_graph% " k:num : term => do
  let source := if k.getNat == 5 then #[wide] else fourStarts
  return Lean.mkRawNatLit (synthesize source).bits

set_option maxHeartbeats 5000000 in
def fiveRows : Atlas := ⟨5, 185, rate_graph% 5⟩

set_option maxHeartbeats 5000000 in
def fourRows : Atlas := ⟨4, 476, rate_graph% 4⟩

set_option maxRecDepth 50000 in
theorem fiveVerified : fiveRows.Verified := by
  unfold Atlas.Verified
  decide +kernel

set_option maxRecDepth 50000 in
theorem fourVerified : fourRows.Verified := by
  unfold Atlas.Verified
  decide +kernel

theorem sharpen_five {w : Word} (close : (action w wide).Perm wide) :
    w.length * 5 + 11 * total true wide w ≤ 8 * total false wide w := by
  exact Atlas.cycle fiveVerified (i := 0) (by decide) (by decide +kernel : wide.Perm (fiveRows.row 0)) (by decide) close

theorem sharpen_four (q : Digit) {w : Word} (close : (action w (four q)).Perm (four q)) :
    w.length * 4 + 11 * total true (four q) w ≤ 8 * total false (four q) w := by
  have base : ∀ q : Digit, (four q).Perm (fourRows.row q.val) ∧ (four q).Nodup ∧ (four q).length = 4 := by decide +kernel
  rw [← (base q).2.2]
  exact Atlas.cycle fourVerified (i := q.val) (by have := q.isLt; change q.val < 476; omega) (base q).1 (base q).2.1 close

end Pinwheel.Collective.Feedback.Rate
