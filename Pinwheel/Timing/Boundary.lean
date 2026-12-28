import Pinwheel.Timing.Clock

/-! Instantly re-evaluate a fixed set of arcs under a new synchronous
interface budget. All terms use one signed integer time unit.

The electrical model, slews, delays, graph, clock tree and path exceptions
are held fixed. Each path belongs to one launch group and ends at a
register or at a port. A group may have independent hold and setup
witnesses. Different external channels can use different budgets. -/
namespace Pinwheel.Timing.Boundary

open Pinwheel.Timing.Closure Pinwheel.Timing.Propagation

structure Budget where
  period : Int
  uncertainty : Int
  minInput : Int
  maxInput : Int
  minOutput : Int
  maxOutput : Int
  deriving Repr

structure Class where
  fromPort : Bool
  toPort : Bool
  deriving Repr

def Budget.incoming (b : Budget) (k : Class) : Span :=
  if k.fromPort then ⟨b.minInput, b.maxInput⟩ else ⟨0, 0⟩

def Budget.outgoing (b : Budget) (k : Class) : Span :=
  if k.toPort then ⟨b.minOutput, b.maxOutput⟩ else ⟨0, 0⟩

/-- Register apertures and output budgets have opposite signs on hold.
For a port the intrinsic hold and setup are zero. -/
def measure (b : Budget) (k : Class) (d capture common : Span) (hold setup : Int) : Margin :=
  let output := b.outgoing k
  Clock.margin ⟨b.period, b.uncertainty, hold - output.lo, setup + output.hi⟩
    (d.add (b.incoming k)) capture common

def difference (k : Class) (before after : Budget) : Effect :=
  let change := after.uncertainty - before.uncertainty
  let early := (after.incoming k).lo - (before.incoming k).lo
  let late := (after.incoming k).hi - (before.incoming k).hi
  ⟨early + (after.outgoing k).lo - (before.outgoing k).lo - change,
   late + (after.outgoing k).hi - (before.outgoing k).hi + change + before.period - after.period⟩

def shift (m : Margin) (e : Effect) : Margin := ⟨m.hold + e.early, m.setup - e.late⟩

theorem translate (k : Class) (before after : Budget) (d capture common : Span) (h s : Int) :
    shift (measure before k d capture common h s) (difference k before after) =
      measure after k d capture common h s := by
  simp only [shift, measure, Clock.margin, difference, Span.add, Margin.mk.injEq]
  omega

/-- The hold and setup minima need not be realized on the same path. -/
def combine (x y : Margin) : Margin := ⟨min x.hold y.hold, min x.setup y.setup⟩

theorem combine_spec (x y : Margin) (e : Effect) (guard : Nat) :
    (shift (combine x y) e).Meets guard ↔ (shift x e).Meets guard ∧ (shift y e).Meets guard := by
  simp only [combine, shift, Margin.Meets]
  omega

def worst (head : Margin) : List Margin → Margin
  | [] => head
  | x :: tail => combine x (worst head tail)

/-- A complete interval test for every path in this class, at any requested
reserve. All members must have the same budget change. -/
theorem worst_spec (first : Margin) (rest : List Margin) (e : Effect) (guard : Nat) :
    (shift (worst first rest) e).Meets guard ↔ ∀ m ∈ first :: rest, (shift m e).Meets guard := by
  induction rest
  all_goals simp_all [worst, combine_spec, and_left_comm]

/-- A fixed observation before adding external delays or uncertainty. -/
structure Path where
  data : Span
  capture : Span
  common : Span
  hold : Int
  setup : Int

def Path.slack (k : Class) (b : Budget) (p : Path) :=
  measure b k p.data p.capture p.common p.hold p.setup

/-- A previously compiled pair of minima decides both acceptance and
rejection for the whole group. In particular, changing the controlling
launch of a different group cannot mask a counterexample in this one. -/
theorem reusable (k : Class) (before after : Budget) (head : Path) (tail : List Path) (guard : Nat) :
    (shift (worst (head.slack k before) (tail.map (Path.slack k before)))
      (difference k before after)).Meets guard ↔
    ∀ p ∈ head :: tail, (p.slack k after).Meets guard := by
  simp [worst_spec, Path.slack, translate]

/-- With a fixed driver and electrical model, how early may an input
arrive? Include min output delay on paths continuing to a port. -/
def requiredInput (m : Margin) (output : Bool) (old next : Budget) (guard : Nat) : Int :=
  guard - (shift m (difference ⟨true, output⟩ old { next with minInput := 0 })).hold

theorem requiredInput_spec (m : Margin) (output : Bool) (old next : Budget) (guard : Nat) :
    requiredInput m output old next guard ≤ next.minInput ↔
      guard ≤ (shift m (difference ⟨true, output⟩ old next)).hold := by
  simp [requiredInput, shift, difference, Budget.incoming, Budget.outgoing]
  omega

end Pinwheel.Timing.Boundary
