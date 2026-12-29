import Pinwheel.Collective.CarryBoot

/-! Two checked additions from arbitrary initial registers to
a host-visible reply and release on all four typed packages. -/
namespace Pinwheel.Collective.Carry.Cold
open Comparison.Board

set_option maxRecDepth 50000 in
private theorem both :
    Quad.check board (script 108 90) mixed ∧ Quad.check board (script 255 1) overflow := by
  decide +kernel

theorem examples (startup : Packages) :
    Sum 108 90 startup ∧ Sum 255 1 startup :=
  ⟨⟨_, Quad.verified both.1 startup, decoded.1⟩,
   ⟨_, Quad.verified both.2 startup, decoded.2⟩⟩

end Pinwheel.Collective.Carry.Cold
