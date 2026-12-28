import Pinwheel.Timing.Clock

/-! Ideal changes in clock arrival, in fixed units. Hold and setup give
oppositely directed difference constraints. A relaxation can only demand
a phase already required of every nonnegative solution. The timing graph,
leaf assignments, sign of a path, and invariance of its other delays under
a clock change are external inputs to this calculation. -/
namespace Pinwheel.Timing.UsefulSkew

open Pinwheel.Timing.Propagation Pinwheel.Timing.Closure

/-- Adding point delays preserves common clock credit. -/
theorem translated (c : Clock.Constraints) (a b common : Span) (x y : Int) :
    Clock.margin c (a.add ⟨x, x⟩) (b.add ⟨y, y⟩) common =
      let m := Clock.margin c a b common
      ⟨m.hold + x - y, m.setup + y - x⟩ := by
  simp only [Clock.margin, Span.add, Margin.mk.injEq]
  omega

structure Edge where
  src : Nat
  dst : Nat
  room : Int
  deriving Repr

def Edge.Holds (e : Edge) (x : Nat → Int) : Prop := x e.dst ≤ x e.src + e.room

/-- Each port uses clock zero, the fixed origin. -/
def Feasible (es : List Edge) (x : Nat → Int) : Prop :=
  x 0 = 0 ∧ (∀ i, 0 ≤ x i) ∧ ∀ e ∈ es, e.Holds x

abbrev Delays := Array Nat

def phase (t : Delays) (i : Nat) : Int := (t[i]?.getD 0 : Nat)

def push (t : Delays) (e : Edge) : Delays :=
  let need := (phase t e.dst - e.room).toNat
  t.modify e.src (max need)

theorem push_le {t : Delays} {x : Nat → Int} {e : Edge}
    (le : ∀ i, phase t i ≤ x i) (h : e.Holds x) (i : Nat) :
    phase (push t e) i ≤ x i := by
  simp only [phase, push, Array.getElem?_modify] at *
  grind [Edge.Holds, Option.getD]

theorem pass_le {es : List Edge} {t : Delays} {x : Nat → Int}
    (le : ∀ i, phase t i ≤ x i) (h : ∀ e ∈ es, e.Holds x) :
    ∀ i, phase (es.foldl push t) i ≤ x i := by
  induction es generalizing t
  case cons e es ih =>
    exact ih (push_le le (h e (.head es))) (fun f hf => h f (.tail e hf))
  case nil => exact le

def iterate (es : List Edge) : Nat → Delays → Delays
  | 0, t => t
  | n+1, t =>
    let next := es.foldl push t
    if next == t then t else iterate es n next

def schedule (es : List Edge) (size fuel : Nat) : Delays :=
  iterate es fuel (Array.replicate size 0)

theorem iterate_le {es : List Edge} {x : Nat → Int} (h : Feasible es x)
    {t : Delays} (le : ∀ i, phase t i ≤ x i) (fuel : Nat) :
    ∀ i, phase (iterate es fuel t) i ≤ x i := by
  induction fuel generalizing t
  case succ n ih =>
    rw [iterate]
    split
    case isFalse => exact ih (pass_le le h.2.2)
    exact le
  case zero => exact le

/-- A finite prefix already gives a lower bound on every leaf.
No conclusion of feasibility follows from running out of fuel. -/
theorem schedule_le {es : List Edge} {x : Nat → Int} (h : Feasible es x)
    (size fuel : Nat) : ∀ i, phase (schedule es size fuel) i ≤ x i := by
  apply iterate_le h
  simp only [phase, Array.getElem?_replicate]
  grind [Feasible, Option.getD]

def accepts (es : List Edge) (t : Delays) : Bool :=
  (phase t 0 == 0) && es.all fun e => decide (phase t e.dst ≤ phase t e.src + e.room)

theorem accepts_iff (es : List Edge) (t : Delays) :
    accepts es t = true ↔ Feasible es (phase t) := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_iff, Feasible, Edge.Holds]
  simp [phase]

/-- It suffices to optimize a subset of paths if a subsequent propagation
through every path accepts the resulting clock phases. -/
theorem least_on_all {chosen all : List Edge} {size fuel : Nat} (sub : chosen ⊆ all)
    (ok : accepts all (schedule chosen size fuel) = true) :
    let plan := phase (schedule chosen size fuel)
    Feasible all plan ∧ ∀ x, Feasible all x → ∀ i, plan i ≤ x i := by
  exact ⟨(accepts_iff ..).mp ok, fun x hx => schedule_le (es := chosen)
    ⟨hx.1, hx.2.1, fun e he => hx.2.2 e (sub he)⟩ size fuel⟩

/-- Integer fs are sufficient for comparisons between whole-fs
phase choices, even when the original slack is negative. -/
theorem to_ticks (step slack x y g : Int) (pos : 0 < step) :
    g * step ≤ slack + x * step - y * step ↔ y ≤ x + (slack / step - g) := by
  rw [show y ≤ x + (slack / step - g) ↔ y - x + g ≤ slack / step by omega]
  rw [Int.le_ediv_iff_mul_le pos, Int.add_mul, Int.sub_mul]
  omega

/-- Any update that demands a positive reference already refutes
nonnegative timing closure, even if propagation has not converged. -/
theorem origin_conflict {es : List Edge} {size fuel : Nat}
    (bad : 0 < phase (schedule es size fuel) 0) : ¬∃ x, Feasible es x := by
  rintro ⟨x, hx⟩
  exact (Int.ne_of_lt (Int.lt_of_lt_of_le bad (schedule_le hx size fuel 0))) hx.1.symm

end Pinwheel.Timing.UsefulSkew
