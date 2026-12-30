import Lean
import Pinwheel.Collective.FeedbackSearch

/-! The elaborator supplies only numerical witnesses. Each proof
checks the literal, including all 15,625 transitions, by kernel
reduction against the checked feedback automaton. -/
namespace Pinwheel.Collective.Feedback.Index

elab "feedback_words% " width:num mask:num advance:num : term => do
  return Lean.mkRawNatLit (synthesize width.getNat mask.getNat advance.getNat)

set_option maxHeartbeats 5000000 in
def plainTable : Nat := feedback_words% 24 0 0

set_option maxRecDepth 50000 in
theorem plain : Verified plainTable 24 0 0 := by
  decide +kernel

theorem all_maps : Complete 24 := complete plain

set_option maxHeartbeats 5000000 in
def conditionalTable : Nat := feedback_words% 28 0x180f 1

set_option maxRecDepth 50000 in
theorem conditional : Verified conditionalTable 28 0x180f 1 := by
  decide +kernel

def certified : Library := library conditional

end Pinwheel.Collective.Feedback.Index
