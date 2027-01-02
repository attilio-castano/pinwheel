import Pinwheel.Collective.Check

/-! Each first decision path from cold on four ports. For the first
case the second mismatch would reverse the order without the flag. -/
namespace Pinwheel.Collective.Comparison
open Program.StreamingReady
open Pipeline

namespace Board

set_option maxRecDepth 50000 in
theorem greater : Checked true false 128 127 := checked (by decide +kernel)

set_option maxRecDepth 50000 in
theorem tied : Checked false true 165 165 := checked (by decide +kernel)

set_option maxRecDepth 50000 in
theorem smaller : Checked true true 127 128 := checked (by decide +kernel)

end Board
end Pinwheel.Collective.Comparison
