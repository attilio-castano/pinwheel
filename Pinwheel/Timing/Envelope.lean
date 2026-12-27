import Pinwheel.Timing.Boundary

/-! Exact clock limits for a nonempty list of path class summaries.
The path groups can have different endpoints, launch ports and corners.
The interface and delays stay fixed as period and uncertainty vary. -/

namespace Pinwheel.Timing.Envelope

open Pinwheel.Timing.Boundary Pinwheel.Timing.Closure

/-- Hold bounds the uncertainty. Setup bounds period minus uncertainty. -/
structure Limits where
  maxUncertainty : Int
  minCycle : Int
  deriving Repr, DecidableEq

def Limits.allows (w : Limits) (period uncertainty : Int) (guard : Nat) : Prop :=
  uncertainty + guard ≤ w.maxUncertainty ∧ w.minCycle + uncertainty + guard ≤ period

def Limits.inter (w v : Limits) : Limits :=
  ⟨min w.maxUncertainty v.maxUncertainty, max w.minCycle v.minCycle⟩

structure Row where
  kind : Class
  measured : Margin

def Row.atClock (r : Row) (old io : Budget) (p u : Int) : Margin :=
  shift r.measured (difference r.kind old { io with period := p, uncertainty := u })

def Row.limits (r : Row) (old io : Budget) : Limits :=
  let m := r.atClock old io 0 0
  ⟨m.hold, -m.setup⟩

theorem row_spec (r : Row) (old io : Budget) (p u : Int) (g : Nat) :
    (r.limits old io).allows p u g ↔ (r.atClock old io p u).Meets g := by
  simp only [Limits.allows, Row.limits, Row.atClock, shift, difference, Budget.incoming,
    Budget.outgoing, Margin.Meets]
  omega

theorem intersect_spec (w v : Limits) (p u : Int) (g : Nat) :
    (w.inter v).allows p u g ↔ w.allows p u g ∧ v.allows p u g := by
  simp only [Limits.inter, Limits.allows]
  omega

def joint (old io : Budget) (head : Row) : List Row → Limits
  | [] => head.limits old io
  | r :: rs => (r.limits old io).inter (joint old io head rs)

theorem joint_spec (old io : Budget) (head : Row) (tail : List Row) (p u : Int) (g : Nat) :
    (joint old io head tail).allows p u g ↔
      ∀ r ∈ head :: tail, (r.atClock old io p u).Meets g := by
  induction tail
  all_goals simp_all [joint, intersect_spec, row_spec, and_left_comm]

def Limits.ceiling (w : Limits) (p : Int) (guard : Nat) : Int :=
  min w.maxUncertainty (p - w.minCycle) - guard

theorem ceiling_spec (w : Limits) (p u : Int) (g : Nat) :
    u ≤ w.ceiling p g ↔ w.allows p u g := by
  simp only [Limits.ceiling, Limits.allows]
  omega

theorem no_period (w : Limits) (u : Int) (g : Nat) :
    (¬ ∃ p : Int, 0 < p ∧ w.allows p u g) ↔ w.maxUncertainty < u + g := by
  simp only [Limits.allows]
  refine ⟨fun h => ?_, fun h ⟨p, hp, hu, hs⟩ => ?_⟩
  · exact Int.lt_of_not_ge fun hu => h ⟨max 1 (w.minCycle + u + g), by omega, hu, by omega⟩
  · omega

/-- Obtain each summary from its possibly large, nonempty set of paths. -/
structure Group where
  kind : Class
  first : Boundary.Path
  rest : List Boundary.Path

def Group.row (old : Budget) (k : Group) : Row :=
  ⟨k.kind, worst (k.first.slack k.kind old) (k.rest.map (Boundary.Path.slack k.kind old))⟩

theorem paths_spec (old io : Budget) (head : Group) (tail : List Group) (p u : Int) (g : Nat) :
    (joint old io (Group.row old head) (tail.map (Group.row old))).allows p u g ↔
    ∀ k ∈ head :: tail, ∀ path ∈ k.first :: k.rest,
      (path.slack k.kind { io with period := p, uncertainty := u }).Meets g := by
  rw [joint_spec]
  simp [Group.row, Row.atClock, reusable]

end Pinwheel.Timing.Envelope
