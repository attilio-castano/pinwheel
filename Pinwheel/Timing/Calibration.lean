import Pinwheel.Timing.Closure

/-! Can one lower bound on hold gain and one upper bound on setup cost
describe a set of routed edits while still predicting the required margin?
Each sample pairs the same pin and condition on both sides of an edit.
Subtract any condition-specific reserves before forming the samples.
All results concern these integer observations, including collateral changes. -/
namespace Pinwheel.Timing.Calibration

open Pinwheel.Timing.Closure

structure Sample where
  prior : Margin
  actual : Margin

def Sample.fits (s : Sample) (g : Int) (e : Effect) : Prop :=
  e.Covers s.prior s.actual ∧ g ≤ s.prior.hold + e.early ∧ g ≤ s.prior.setup - e.late

theorem fits_iff (s : Sample) (g : Nat) (e : Effect) :
    s.fits g e ↔ e.Covers s.prior s.actual ∧
      ∀ m, e.Covers s.prior m → m.Meets g := by
  rw [← Margin.robust, Window.accepts_iff]
  simp only [Sample.fits, Margin.window]
  apply and_congr_right
  omega

structure Limits where
  need : Int
  gain : Int
  cost : Int
  room : Int
  deriving DecidableEq

def Sample.limits (s : Sample) : Limits :=
  ⟨-s.prior.hold, s.actual.hold - s.prior.hold, s.prior.setup - s.actual.setup, s.prior.setup⟩

def Limits.inter (a b : Limits) : Limits :=
  ⟨max a.need b.need, min a.gain b.gain, max a.cost b.cost, min a.room b.room⟩

def Limits.allows (r : Limits) (g : Int) (e : Effect) : Prop :=
  r.need + g ≤ e.early ∧ e.early ≤ r.gain ∧ r.cost ≤ e.late ∧ e.late ≤ r.room - g

def jointLimits (first : Sample) : List Sample → Limits
  | [] => first.limits
  | s :: ss => s.limits.inter (jointLimits first ss)

theorem one (s : Sample) (g : Int) (e : Effect) :
    s.limits.allows g e ↔ s.fits g e := by
  simp only [Limits.allows, Sample.limits, Sample.fits, Effect.Covers]
  omega

theorem combine (a b : Limits) (g : Int) (e : Effect) :
    (a.inter b).allows g e ↔ a.allows g e ∧ b.allows g e := by
  simp only [Limits.allows, Limits.inter]
  omega

theorem joint_spec (first : Sample) (rest : List Sample) (g : Int) (e : Effect) :
    (jointLimits first rest).allows g e ↔ ∀ s ∈ first :: rest, s.fits g e := by
  induction rest
  all_goals simp_all [jointLimits, one, combine, and_left_comm]

def Limits.peak (r : Limits) : Int :=
  min (r.gain - r.need) (r.room - r.cost)

/-- The same two numbers must both enclose every observed change and
justify every pre-route decision. Negative optima measure how far this
model falls short. They do not imply negative physical slack. -/
theorem feasible (first : Sample) (rest : List Sample) (g : Int) :
    (∃ e, ∀ s ∈ first :: rest, s.fits g e) ↔ g ≤ (jointLimits first rest).peak := by
  simp only [← joint_spec]
  generalize jointLimits first rest = r
  refine ⟨fun ⟨e, h⟩ => ?_, fun h => ⟨⟨r.gain, r.cost⟩, ?_⟩⟩
  all_goals simp only [Limits.allows, Limits.peak] at h ⊢
  all_goals omega

end Pinwheel.Timing.Calibration
