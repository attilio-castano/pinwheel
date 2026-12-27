import Pinwheel.Timing.Clock

/-! Derate sensitivity with fixed propagation delays, checks and path families.
Cancel the common clock prefix before applying early and late scale factors.
Each remaining path has affine slack as a function of the derate. Its minimum
over a family need not be affine. Derive two bounds on that minimum from
three equally spaced measurements, and an exact test for the first violation.

For a fraction n / d of the interval from middle to right, evaluate slack
multiplied by d. This avoids rounding. For the 8×4 one example uses
6%, 7% and 8%. Use d = 100 for a whole basis point test. -/

namespace Pinwheel.Timing.Sensitivity

structure Triple where
  left : Int
  mid : Int
  right : Int
  deriving Repr, DecidableEq

def Triple.atRate (s : Triple) (n d : Int) : Int :=
  (d - n) * s.mid + n * s.right

def Triple.upper (s : Triple) (n d : Int) : Int :=
  (d - n) * s.mid + n * (2 * s.mid - s.left)

def Triple.affine (s : Triple) : Prop :=
  s.left + s.right = 2 * s.mid

open Pinwheel.Timing.Propagation Pinwheel.Timing.Closure

/-- Scale data and clock suffixes. Fixed port offsets can be included
in the check constants. At rate (base + n/d)%, use d copies of the units
in the graph for every fixed aperture, uncertainty and period. -/
def rateSpan (base : Int) (x : Span) (n d : Int) : Span :=
  ⟨((100 - base) * d - n) * x.lo, ((100 + base) * d + n) * x.hi⟩

def rateSlack (base : Int) (c : Clock.Constraints) (data capture shared : Span) (n d : Int) : Margin :=
  let scaled : Clock.Constraints :=
    ⟨d * c.period, d * c.uncertainty, d * c.hold, d * c.setup⟩
  let common := rateSpan base shared n d
  Clock.margin scaled (common.add (rateSpan base data n d)) (common.add (rateSpan base capture n d)) common

def sample (f : Int → Int → Margin) (value : Margin → Int) : Triple :=
  ⟨value (f (-1) 1), value (f 0 1), value (f 1 1)⟩

theorem path_rate (base : Int) (c : Clock.Constraints) (data capture shared : Span) (n d : Int) :
    let f := rateSlack base c data capture shared
    let h := sample f Margin.hold
    let s := sample f Margin.setup
    h.affine ∧ s.affine ∧ f n d = ⟨h.atRate n d, s.atRate n d⟩ := by
  simp only [sample, rateSlack, Clock.cancellation, Triple.affine, Triple.atRate]
  simp [Clock.margin, rateSpan, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_left_comm, Int.mul_comm]
  simp only [← Int.mul_assoc]
  omega

/-- One timing check at one endpoint in one corner, including both polarities. -/
structure Check where
  sample : Triple
  paths : List Triple

def Check.measured (c : Check) : Prop :=
  (∀ p ∈ c.paths, p.affine ∧ c.sample.left ≤ p.left ∧ c.sample.mid ≤ p.mid ∧
    c.sample.right ≤ p.right) ∧ ∃ p ∈ c.paths, p.mid = c.sample.mid

def Check.closes (c : Check) (n d : Int) : Prop :=
  ∀ p ∈ c.paths, 0 ≤ p.atRate n d

/-- Endpoints with nonnegative right slack are safe throughout the interval.
When the right slack is negative require equality of the two secant slopes. -/
def Check.valid (c : Check) : Prop :=
  c.measured ∧ 0 ≤ c.sample.mid ∧ (c.sample.right < 0 → c.sample.affine)

theorem bounds {c : Check} (hc : c.measured) {n d : Int} (hn : 0 ≤ n) (hd : n ≤ d) :
    (∀ p ∈ c.paths, c.sample.atRate n d ≤ p.atRate n d) ∧
    ∃ p ∈ c.paths, p.atRate n d ≤ c.sample.upper n d := by
  obtain ⟨all, p, hp, eq⟩ := hc
  refine ⟨fun q hq => ?_, p, hp, ?_⟩
  · exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (all q hq).2.2.1 (Int.sub_nonneg.mpr hd))
      (Int.mul_le_mul_of_nonneg_left (all q hq).2.2.2 hn)
  rw [Triple.atRate, Triple.upper, eq]
  refine Int.add_le_add (Int.le_refl _) (Int.mul_le_mul_of_nonneg_left ?_ hn)
  obtain ⟨(aff : p.left + p.right = 2 * p.mid), left, _⟩ := all p hp
  omega

theorem check_iff {c : Check} (hc : c.valid) {n d : Int} (hn : 0 ≤ n) (hd : n ≤ d) :
    c.closes n d ↔ 0 ≤ c.sample.atRate n d := by
  obtain ⟨lower, p, hp, upper⟩ := bounds hc.1 hn hd
  refine ⟨fun h => ?_, fun h q hq => Int.le_trans h (lower q hq)⟩
  by_cases hr : c.sample.right < 0
  · have line : 2 * c.sample.mid - c.sample.left = c.sample.right :=
      Int.sub_eq_iff_eq_add'.mpr (Eq.symm (hc.2.2 hr))
    simpa only [Triple.upper, Triple.atRate, line] using Int.le_trans (h p hp) upper
  exact Int.add_nonneg (Int.mul_nonneg (Int.sub_nonneg.mpr hd) hc.2.1)
    (Int.mul_nonneg hn (Int.not_lt.mp hr))

def critical (cases : List Check) : List Triple :=
  (cases.map Check.sample).filter (·.right < 0)

theorem critical_iff (cases : List Check) (valid : ∀ c ∈ cases, c.valid)
    {n d : Int} (hn : 0 ≤ n) (hd : n ≤ d) :
    (∀ c ∈ cases, c.closes n d) ↔ ∀ s ∈ critical cases, 0 ≤ s.atRate n d := by
  constructor
  · intro all s hs
    obtain ⟨c, h, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hs).1
    exact (check_iff (valid c h) hn hd).mp (all c h)
  intro good c h
  apply (check_iff (valid c h) hn hd).mpr
  by_cases hr : c.sample.right < 0
  · exact good _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c, h, rfl⟩, decide_eq_true hr⟩)
  exact Int.add_nonneg (Int.mul_nonneg (Int.sub_nonneg.mpr hd) (valid c h).2.1)
    (Int.mul_nonneg hn (Int.not_lt.mp hr))

end Pinwheel.Timing.Sensitivity
