import Pinwheel.Timing.Cut
import Pinwheel.Timing.Clock

/-! A paired graph for an edit that preserves all launch, capture and
transition identities. Its signed weights compare the new layout with
the earlier cut prediction. Clock and data arc correspondence, measured
delays and coverage by the exported graph remain premises. -/
namespace Pinwheel.Timing.Spillover
open Pinwheel.Timing.Closure Pinwheel.Timing.Propagation Pinwheel.Timing.Cut

/-- A lower bound on every path's change also limits the movement of
the minimum. A negative movement provides a counterexample even if the
new critical path was not previously critical. -/
theorem bound {α : Type} {old actual : α → Margin} {hit : α → Bool}
    {base marked result : Margin} {k early late : Nat}
    (he : early ≤ k) (hl : late ≤ k)
    (plain : Summary old base)
    (tagged : Summary (fun p => probe (old p) (hit p) k) marked)
    (observed : Summary actual result) (r : Margin)
    (each : ∀ p,
      (faster (old p) (hit p) early late).hold + r.hold ≤ (actual p).hold ∧
      (faster (old p) (hit p) early late).setup + r.setup ≤ (actual p).setup) :
    (forecast base marked k early late).hold + r.hold ≤ result.hold ∧
    (forecast base marked k early late).setup + r.setup ≤ result.setup := by
  rw [observed]
  intro p
  have limits := (forecast_exact he hl plain tagged _ _).mp ⟨Int.le_refl _, Int.le_refl _⟩ p
  exact ⟨Int.le_trans (Int.add_le_add_right limits.1 _) (each p).1,
    Int.le_trans (Int.add_le_add_right limits.2 _) (each p).2⟩

/-- The signed changes of two arc delays can be in either order. Add
a potential difference to the late change so the new arc is ordered.
The potential is zero at each launch and common at every endpoint. -/
def step (prior next credit : Span) (u v : Int) : Span :=
  ⟨next.lo - prior.lo + credit.lo, next.hi - prior.hi + credit.hi + v - u⟩

inductive Along : Int → Span → Span → Span → Span → Prop where
  | empty : Along 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
  | edge {u v a b c d x y z} (before : Along u a b c d) :
      Along v (a.add x) (b.add y) (c.add z) (d.add (step x y z u v))

theorem telescope {a b c d : Span} {v : Int} (path : Along v a b c d) :
    d = step a b c 0 v := by
  induction path
  case' edge _ ih => rw [ih]
  all_goals simp only [step, Span.add, Span.mk.injEq]
  all_goals omega

/-- Enclose both signed changes on a clock arc. The common prefix
cancels, so adding these enclosures only matters on the suffixes. -/
def encloses (a b d : Span) : Prop := d.lo ≤ b.lo - a.lo ∧ b.hi - a.hi ≤ d.hi

def cover (a b : Span) : Span :=
  ⟨min (b.lo - a.lo) (b.hi - a.hi), max (b.lo - a.lo) (b.hi - a.hi)⟩

def credit (hit : Bool) (early late : Nat) : Span :=
  if hit then ⟨early, late⟩ else ⟨0, 0⟩

/-- Fixed external budgets are subtracted from the paired graph.
Only the check values at the capture pin may change. -/
def difference (old new : Clock.Constraints) (v : Int) : Clock.Constraints :=
  ⟨new.period - old.period, new.uncertainty - old.uncertainty,
   new.hold - old.hold, new.setup - old.setup - v⟩

def slack (limits : Clock.Constraints) (launch data capture : Span) : Margin :=
  Clock.margin limits (launch.add data) capture ⟨0, 0⟩

/-- The measured slack change on this path dominates the paired score.
No assumption is needed about preservation of the worst launch. -/
theorem residual {a b d launch₀ launch₁ launch capture₀ capture₁ capture : Span}
    {old new : Clock.Constraints} {v : Int} {hit : Bool} {early late : Nat}
    (path : Along v a b (credit hit early late) d)
    (l : encloses launch₀ launch₁ launch) (c : encloses capture₀ capture₁ capture) :
    let predicted := faster (slack old launch₀ a capture₀) hit early late
    let delta := slack (difference old new v) launch d capture
    let observed := slack new launch₁ b capture₁
    predicted.hold + delta.hold ≤ observed.hold ∧
      predicted.setup + delta.setup ≤ observed.setup := by
  rw [telescope path]
  cases hit
  all_goals simp [slack, faster, difference, credit, step, Clock.margin, Span.add, encloses] at l c ⊢
  all_goals omega

theorem cover_step {a b d : Span} (h : encloses a b d) (x y : Span) :
    encloses (a.add x) (b.add y) (d.add (cover x y)) := by
  dsimp only [encloses, Span.add, cover] at h ⊢
  omega

/-- A local difference inequality suffices even for negative delays. -/
theorem ordered (a b c : Span) (u v : Int)
    (h : u + (b.lo - a.lo + c.lo) - (b.hi - a.hi + c.hi) ≤ v) :
    (step a b c u v).lo ≤ (step a b c u v).hi := by
  dsimp only [step]
  omega

/-- A lost minimum forces an actual path below its own prediction.
The bound is class-specific, so slack elsewhere cannot mask a miss. -/
theorem counterexample {α : Type} {predicted actual : α → Margin} {m n : Margin}
    (p : Summary predicted m) (q : Summary actual n)
    (lost : n.hold < m.hold ∨ n.setup < m.setup) :
    ∃ a, (actual a).hold < (predicted a).hold ∨ (actual a).setup < (predicted a).setup := by
  refine Classical.byContradiction fun no => ?_
  suffices m.hold ≤ n.hold ∧ m.setup ≤ n.setup by omega
  rw [q]
  intro a
  have lo := (p _ _).mp ⟨Int.le_refl _, Int.le_refl _⟩ a
  have ok := not_exists.mp no a
  omega

end Pinwheel.Timing.Spillover
