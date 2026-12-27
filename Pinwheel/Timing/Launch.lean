import Pinwheel.Timing.Propagation

/-! Vary just the earliest launch of each input. Pair every observed arrival
at a port and PVT with every corresponding macro hold. Input slew, maximum
delay, clock and the physical path set are fixed. The archive adapter must
supply the matching pin identities and observations in a common unit. -/
namespace Pinwheel.Timing.Launch

open Pinwheel.Timing.Closure Pinwheel.Timing.Propagation

structure Channel where
  reference : Int
  latest : Int
  hold : Int
  others : List Int
  arrival : Span
  samples : List Span

def least (x : Int) : List Int → Int
  | [] => x
  | y :: ys => min y (least x ys)

def rangeOf (x : Span) : List Span → Span
  | [] => x
  | y :: ys => y.hull (rangeOf x ys)

def Channel.window (c : Channel) : Window :=
  let r := rangeOf c.arrival c.samples
  ⟨c.reference - r.lo - least c.hold c.others, c.latest - r.hi⟩

def Channel.fits (c : Channel) (d : Int) (j g : Nat) : Prop :=
  ∀ h ∈ c.hold :: c.others, ∀ r ∈ c.arrival :: c.samples,
    ∀ t : Int, d - j ≤ t → t ≤ d + j →
      g ≤ h + (r.lo - c.reference) + t ∧ r.hi + t ≤ c.latest

def shared (c : Channel) : List Channel → Window
  | [] => c.window
  | x :: xs => x.window.inter (shared c xs)

theorem allHolds (x : Int) (xs : List Int) (u : Int) (p : Prop) :
    u ≤ least x xs ∧ p ↔ ∀ h ∈ x :: xs, u ≤ h ∧ p := by
  induction xs
  all_goals simp_all [least, Int.le_min]
  grind

theorem enclose (x : Span) (xs : List Span) (a b : Int) :
    a ≤ (rangeOf x xs).lo ∧ (rangeOf x xs).hi ≤ b ↔
      ∀ r ∈ x :: xs, a ≤ r.lo ∧ r.hi ≤ b := by
  induction xs
  all_goals simp_all [rangeOf, Span.hull, Int.le_min, Int.max_le]
  grind

theorem times (a b h d : Int) (j g : Nat) (r : Span) :
    a - h - (d - j - g) ≤ r.lo ∧ r.hi ≤ b - (d + j) ↔
      ∀ t : Int, d - j ≤ t → t ≤ d + j → g ≤ h + (r.lo - a) + t ∧ r.hi + t ≤ b := by
  refine ⟨fun _ _ _ _ => ?_, fun hyp => ?_⟩
  · omega
  have h₁ := hyp (d - j) (Int.le_refl _) (by omega)
  have h₂ := hyp (d + j) (by omega) (Int.le_refl _)
  omega

theorem row (c : Channel) (h d : Int) (j g : Nat) :
    c.reference - (rangeOf c.arrival c.samples).lo - (d - j - g) ≤ h ∧
      (rangeOf c.arrival c.samples).hi ≤ c.latest - (d + j) ↔
    ∀ r ∈ c.arrival :: c.samples, ∀ t : Int, d - j ≤ t → t ≤ d + j →
      g ≤ h + (r.lo - c.reference) + t ∧ r.hi + t ≤ c.latest := by
  simp only [← times]
  rw [← enclose]
  omega

theorem channel (c : Channel) (d : Int) (j g : Nat) :
    c.window.accepts ⟨d - j - g, d + j⟩ = true ↔ c.fits d j g := by
  simp only [Window.accepts_iff, Channel.window, Channel.fits, ← row]
  rw [← allHolds]
  omega

/-- Exact nominal launch interval, including all pairings within each channel. -/
theorem common (c : Channel) (cs : List Channel) (d : Int) (j g : Nat) :
    (shared c cs).accepts ⟨d - j - g, d + j⟩ = true ↔ ∀ x ∈ c :: cs, x.fits d j g := by
  induction cs
  all_goals simp_all [shared, Window.inter_accepts, channel, and_left_comm]

/-- Translate the old winning launch for an upper bound and the new one
for a lower bound, even if they moved in opposite directions. -/
theorem winners {ι : Type} (slack advance : ι → Int) (old new : ι)
    (before : ∀ p, slack old ≤ slack p)
    (after : ∀ p, slack new - advance new ≤ slack p - advance p) :
    slack old - advance new ≤ slack new - advance new ∧
      slack new - advance new ≤ slack old - advance old :=
  ⟨Int.sub_le_sub_right (before new) _, after old⟩

end Pinwheel.Timing.Launch
