import Pinwheel.Timing.Boundary
import Pinwheel.Timing.Sensitivity

/-! First crossing of a minimum of affine path slacks. Sample once at
the origin and again at the proposed rational boundary. Each path has
fixed delays, constraints and a constant reserve, as in `path_rate`.
The active path is allowed to change, even within a single class. -/
namespace Pinwheel.Timing.Crossing

open Pinwheel.Timing.Sensitivity

structure Reading where
  origin : Int
  edge : Int
  deriving Repr

/-- Each path has lower bounds at the two observations. Every edge
minimum is attained, possibly by a different path than at the origin. -/
def Observed (paths : List Triple) (table : List Reading) (a b : Int) : Prop :=
  (∀ p ∈ paths, ∃ r ∈ table, r.origin ≤ p.mid ∧ r.edge ≤ p.atRate a b) ∧
  (∀ r ∈ table, ∃ p ∈ paths, p.atRate a b = r.edge)

def boundary (table : List Reading) : Bool :=
  table.all (fun r => decide (0 < r.origin ∧ 0 ≤ r.edge)) &&
    table.any (fun r => decide (r.edge = 0))

theorem interpolation (p : Triple) (a b n d : Int) :
    a * p.atRate n d = (a * d - n * b) * p.mid + n * p.atRate a b := by
  grind [Triple.atRate]

/-- For a positive boundary fraction a/b and any nonnegative trial
fraction n/d, no path fails exactly when n/d ≤ a/b. Only the
nonnegative numerators and the positivity of a enter the algebra. -/
theorem closes_iff {paths : List Triple} {table : List Reading} {a b n d : Int}
    (obs : Observed paths table a b) (edge : boundary table) (ha : 0 < a) (hn : 0 ≤ n) :
    (∀ p ∈ paths, 0 ≤ p.atRate n d) ↔ n * b ≤ a * d := by
  simp only [boundary, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at edge
  have safe (p : Triple) (hp : p ∈ paths) : 0 < p.mid ∧ 0 ≤ p.atRate a b := by
    grind [Observed]
  refine ⟨fun all => ?_, fun le p hp => ?_⟩
  · obtain ⟨r, hr, hz⟩ := edge.2
    obtain ⟨p, hp, h⟩ := obs.2 r hr
    refine Int.sub_nonneg.mp (Int.nonneg_of_mul_nonneg_left ?_ (safe p hp).1)
    simpa only [interpolation p a b n d, h, hz, Int.mul_zero, Int.add_zero] using
      Int.mul_nonneg (Int.le_of_lt ha) (all p hp)
  refine Int.nonneg_of_mul_nonneg_right ?_ ha
  rw [interpolation p a b]
  exact Int.add_nonneg (Int.mul_nonneg (Int.sub_nonneg.mpr le) (Int.le_of_lt (safe p hp).1))
    (Int.mul_nonneg hn (safe p hp).2)

open Pinwheel.Timing.Propagation Pinwheel.Timing.Boundary

def scaleBudget (b : Budget) (d : Int) : Budget :=
  ⟨d * b.period, d * b.uncertainty, d * b.minInput, d * b.maxInput,
    d * b.minOutput, d * b.maxOutput⟩

def effective (k : Class) (b : Budget) (h s : Int) : Clock.Constraints :=
  ⟨b.period, b.uncertainty, h - (b.outgoing k).lo - (b.incoming k).lo,
    s + (b.outgoing k).hi + (b.incoming k).hi⟩

/-- The graph reader expects the stock interface even for scaled arcs.
Scale intrinsic register checks in the file, then translate each path
class to the scaled target budget. This gives precisely the affine path
slack of `path_rate`, including both port offsets. -/
theorem projected (k : Class) (stock target : Budget) (base n d h s : Int)
    (data capture shared : Span) :
    let common := rateSpan base shared n d
    let raw := measure stock k (common.add (rateSpan base data n d))
      (common.add (rateSpan base capture n d)) common (d * h) (d * s)
    shift raw (difference k stock (scaleBudget target d)) =
      rateSlack base (effective k target h s) data capture shared n d := by
  simp only [translate]
  grind [Boundary.measure, rateSlack, Clock.margin, scaleBudget, effective, Span.add,
    Budget.incoming, Budget.outgoing]

end Pinwheel.Timing.Crossing
