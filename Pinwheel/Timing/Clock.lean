import Pinwheel.Timing.Propagation

/-! Launch-dependent common clock correction. The clock tree and the
ability to factor out a *shared* segment are premises. The common delay
may vary between observations. It has the same value on both sides of
one comparison. Units must be consistent throughout a graph. -/
namespace Pinwheel.Timing.Clock

open Pinwheel.Timing.Closure Pinwheel.Timing.Propagation

structure Constraints where
  period : Int
  uncertainty : Int
  hold : Int
  setup : Int
  deriving Repr

def margin (c : Constraints) (arrival capture common : Span) : Margin :=
  let correction := common.hi - common.lo
  ⟨arrival.lo - capture.hi + correction - c.uncertainty - c.hold,
   c.period + capture.lo - arrival.hi + correction - c.uncertainty - c.setup⟩

theorem cancellation (c : Constraints) (data clock shared : Span) :
    margin c (shared.add data) (shared.add clock) shared = margin c data clock ⟨0, 0⟩ := by
  simp only [margin, Span.add, Margin.mk.injEq]
  omega

/-- Each bound remains valid for every concrete delay in the two
independent suffixes and every common prefix value. -/
theorem sound (c : Constraints) (data clock shared : Span) (p d k : Int)
    (arrives : data.has d) (captures : clock.has k) :
    let m := margin c (shared.add data) (shared.add clock) shared
    m.hold ≤ (p + d) - (p + k) - c.uncertainty - c.hold ∧
    m.setup ≤ c.period + (p + k) - (p + d) - c.uncertainty - c.setup := by
  simp only [margin, Span.add, Span.has] at *
  omega

end Pinwheel.Timing.Clock
