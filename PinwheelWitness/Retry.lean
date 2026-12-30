import Lean
import Pinwheel.Collective.RetrySearch

/-! Use the search only to propose numerals. Check the words
for all 3,125 maps with and without the charge constraint. -/
namespace Pinwheel.Collective.Retry.Index

elab "retry_words% " fixed:num : term => do
  return Lean.mkRawNatLit (generate (fixed.getNat != 0))

set_option maxHeartbeats 8000000 in
def shortTable : Nat := retry_words% 0

set_option maxHeartbeats 8000000 in
def flatTable : Nat := retry_words% 1

set_option maxRecDepth 50000 in
theorem short : Verified shortTable 23 none := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem flat : Verified flatTable 40 (some 8) := by
  decide +kernel

theorem all_maps : Complete 23 := complete short

theorem fixed_price : Balanced 40 32 := balanced flat

end Pinwheel.Collective.Retry.Index
