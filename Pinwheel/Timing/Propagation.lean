import Pinwheel.Timing.Closure

/-! A checked single-pass timing graph. Pin transitions are separate vertices.
Vertex zero is a virtual launch at time zero. Arcs out of it encode launch
windows, including clock latencies and input budgets. Signed delays allow
clock corrections or negative characterized increments.

`propagate` is a fast candidate generator. The certificate obligation is
local on every arc, independent of traversal order or implementation. -/
namespace Pinwheel.Timing.Propagation

open Pinwheel.Timing.Closure

structure Span where
  lo : Int
  hi : Int
  deriving Repr, BEq

def Span.has (s : Span) (t : Int) : Prop := s.lo ≤ t ∧ t ≤ s.hi

def Span.add (a b : Span) : Span := ⟨a.lo + b.lo, a.hi + b.hi⟩

def Span.hull (a b : Span) : Span := ⟨min a.lo b.lo, max a.hi b.hi⟩

structure Arc where
  src : Nat
  dst : Nat
  delay : Span
  deriving Repr

/-- Only finite paths from the launch vertex contribute. -/
inductive Arrives (graph : List Arc) : Nat → Int → Prop where
  | origin : Arrives graph 0 0
  | step {arc t d} (mem : arc ∈ graph) (prior : Arrives graph arc.src t)
      (valid : arc.delay.has d) : Arrives graph arc.dst (t + d)

abbrev Table := Array (Option Span)

def lookup (table : Table) (v : Nat) : Option Span := table[v]?.join

def Covers (table : Table) (v : Nat) (time : Int) : Prop :=
  ∃ s, lookup table v = some s ∧ s.has time

def contains (target : Option Span) (window : Span) : Bool :=
  match target with
  | none => false
  | some s => decide (s.lo ≤ window.lo ∧ window.hi ≤ s.hi)

def localCheck (table : Table) (arc : Arc) : Bool :=
  match lookup table arc.src with
  | none => true
  | some s => contains (lookup table arc.dst) (s.add arc.delay)

def check (graph : List Arc) (table : Table) : Bool :=
  contains (lookup table 0) ⟨0, 0⟩ && graph.all (localCheck table)

theorem inside {table : Table} {v t} {s : Span}
    (valid : contains (lookup table v) s = true) (member : s.has t) : Covers table v t :=
  match h : lookup table v with
  | none => False.elim (Bool.false_ne_true (h ▸ valid : contains none s = true))
  | some target =>
    let bounds : target.lo ≤ s.lo ∧ s.hi ≤ target.hi :=
      of_decide_eq_true (h ▸ valid : contains (some target) s = true)
    ⟨target, h, Int.le_trans bounds.1 member.1, Int.le_trans member.2 bounds.2⟩

/-- No concrete arrival along any represented path escapes an accepted table,
even if the submitted graph order or the generator is wrong. -/
theorem check_sound (graph : List Arc) (table : Table) (ok : check graph table = true)
    {v t} (path : Arrives graph v t) : Covers table v t := by
  induction path
  case step arc t d mem _ valid ih =>
    obtain ⟨s, hs, prior⟩ := ih
    have safe := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 arc mem
    simp only [localCheck, hs] at safe
    exact inside safe ⟨Int.add_le_add prior.1 valid.1, Int.add_le_add prior.2 valid.2⟩
  exact inside (Bool.and_eq_true_iff.mp ok).1 ⟨Int.le_refl _, Int.le_refl _⟩

/-- Traverse arcs with producers before consumers. Missing upstream labels
are safe only if they remain unreachable. An out-of-order update which
loses an extremum is caught by `check`. -/
def relax (table : Table) (arc : Arc) : Table :=
  match lookup table arc.src with
  | none => table
  | some a =>
    let next := a.add arc.delay
    let value := match lookup table arc.dst with
      | none => next
      | some b => b.hull next
    table.setIfInBounds arc.dst (some value)

def propagate (vertices : Nat) (graph : List Arc) : Option Table :=
  let initial : Table := (Array.replicate vertices none).setIfInBounds 0 (some ⟨0, 0⟩)
  let table := graph.foldl relax initial
  if check graph table then some table else none

def Span.margin (s : Span) (holdUntil setupBy : Int) : Margin :=
  ⟨s.lo - holdUntil, setupBy - s.hi⟩

/-- Connect the checked graph to the repair selector. Every represented
path remains in the required aperture after any delay in the interval,
with fixed deadlines and the same set of paths. -/
theorem repaired (graph : List Arc) (table : Table) (ok : check graph table = true)
    {v t} (path : Arrives graph v t) (s : Span) (found : lookup table v = some s)
    (holdUntil setupBy : Int) (guard : Nat) (e : Effect)
    (fit : ((s.margin holdUntil setupBy).window guard).accepts e = true)
    (d : Int) (lo : e.early ≤ d) (hi : d ≤ e.late) :
    holdUntil + guard ≤ t + d ∧ t + d ≤ setupBy - guard := by
  obtain ⟨a, eq, member⟩ := check_sound graph table ok path
  have same := Option.some.inj (eq.symm.trans found)
  simp only [same, Span.has, Window.accepts_iff, Margin.window, Span.margin] at member fit
  omega

theorem propagate_checked {n : Nat} {graph : List Arc} {table : Table}
    (success : propagate n graph = some table) : check graph table = true := by
  simp [propagate] at success
  exact success.2 ▸ success.1

end Pinwheel.Timing.Propagation
