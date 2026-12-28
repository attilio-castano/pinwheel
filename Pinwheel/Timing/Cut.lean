import Pinwheel.Timing.Propagation

/-! Test whether speeding up selected data arcs can close setup without
losing hold. Mark each path bypassing the selection with one artificial
delay. Two propagations then suffice for any bounded common change,
including switches of the critical path. Early and late shifts can differ.
These are path-level hypotheses. Routing and slew changes may break them. -/

namespace Pinwheel.Timing.Cut

open Pinwheel.Timing.Closure

/-- The pair really is the pair of minima, with no requirement that
the controlling paths be the same or even from the same corner. -/
def Summary {α : Type} (paths : α → Margin) (m : Margin) : Prop :=
  ∀ h s : Int, (h ≤ m.hold ∧ s ≤ m.setup) ↔
    ∀ p, h ≤ (paths p).hold ∧ s ≤ (paths p).setup

def probe (m : Margin) (hit : Bool) (k : Nat) : Margin :=
  if hit then m else ⟨m.hold + k, m.setup - k⟩

def faster (m : Margin) (hit : Bool) (early late : Nat) : Margin :=
  if hit then ⟨m.hold - early, m.setup + late⟩ else m

/-- No need for an unbounded sentinel or infinite path slack. -/
def forecast (base marked : Margin) (k early late : Nat) : Margin :=
  ⟨min base.hold (marked.hold - early), min (base.setup + late) (marked.setup + k)⟩

theorem forecast_exact {α : Type} {paths : α → Margin} {hit : α → Bool}
    {base marked : Margin} {k early late : Nat} (he : early ≤ k) (hl : late ≤ k)
    (plain : Summary paths base)
    (tagged : Summary (fun p => probe (paths p) (hit p) k) marked) :
    Summary (fun p => faster (paths p) (hit p) early late)
      (forecast base marked k early late) := by
  intro h s
  refine Iff.trans (b := (h ≤ base.hold ∧ s - late ≤ base.setup) ∧
    (h + early ≤ marked.hold ∧ s - k ≤ marked.setup)) ?_ ?_
  case' refine_2 =>
    rw [plain, tagged, ← forall_and]
    refine forall_congr' fun p => ?_
    cases c : hit p
    all_goals simp only [probe, faster, c, Bool.false_eq_true, ↓reduceIte]
  case' refine_1 => dsimp only [forecast]
  all_goals omega

/-- This is an exact test against every adverse change within the stated
bounds. Unselected paths need no timing change. Real net effects on those
paths must be checked separately after placement and extraction. -/
def protects {α : Type} (paths : α → Margin) (hit : α → Bool) (early late g : Nat) : Prop :=
  ∀ p, ∀ x : Margin,
    (faster (paths p) (hit p) early late).hold ≤ x.hold →
    (faster (paths p) (hit p) early late).setup ≤ x.setup → x.Meets g

theorem protects_iff {α : Type} {paths : α → Margin} {hit : α → Bool}
    {base marked : Margin} {k early late : Nat} (he : early ≤ k) (hl : late ≤ k)
    (plain : Summary paths base)
    (tagged : Summary (fun p => probe (paths p) (hit p) k) marked) (g : Nat) :
    protects paths hit early late g ↔
      (g : Int) ≤ base.hold ∧ (g : Int) + early ≤ marked.hold ∧
      (g : Int) ≤ base.setup + late ∧ (g : Int) ≤ marked.setup + k := by
  have hs := forecast_exact he hl plain tagged g g
  refine Iff.trans ?_ (hs.symm.trans ?_)
  · exact ⟨fun valid p => valid p _ (Int.le_refl _) (Int.le_refl _),
      fun ok p _ h s => ⟨Int.le_trans (ok p).1 h, Int.le_trans (ok p).2 s⟩⟩
  dsimp only [forecast]
  omega

open Pinwheel.Timing.Propagation

/-- Count selected edges and probe delays from a launch to a vertex.
Either count could in principle exceed one. -/
inductive Count (graph : List Arc) (hit tag : Arc → Nat) (start : Nat) :
    Nat → Nat → Nat → Prop where
  | source : Count graph hit tag start start 0 0
  | step {arc i j} (mem : arc ∈ graph) (prior : Count graph hit tag start arc.src i j) :
      Count graph hit tag start arc.dst (i + hit arc) (j + tag arc)

/-- Assign sides 0 and 1 of a cut. The single local equation must hold
on every arc. It excludes a path that uses two selected cells, returns
to the start side, or receives a mark as well as a speed change. -/
theorem single_crossing {graph : List Arc} {hit tag : Arc → Nat}
    {start sink i j : Nat} (path : Count graph hit tag start sink i j)
    (side : Nat → Nat) (beginAt : side start = 0) (endAt : side sink = 1)
    (localRule : ∀ a ∈ graph, side a.src + hit a + tag a = side a.dst) :
    (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by
  suffices i + j = side sink by omega
  clear endAt
  induction path
  case' step arc _ _ mem _ _ => rw [← localRule arc mem]
  all_goals omega

structure Row where
  base : Margin
  marked : Margin
  deriving Repr

def Row.safe (r : Row) (k early late g : Nat) : Prop :=
  (forecast r.base r.marked k early late).Meets g

private def meet (a b : Margin) : Margin :=
  ⟨min a.hold b.hold, min a.setup b.setup⟩

def combine (first : Row) : List Row → Row
  | [] => first
  | r :: rs =>
    let tail := combine first rs
    ⟨meet r.base tail.base, meet r.marked tail.marked⟩

theorem combine_safe (first : Row) (rest : List Row) (k early late g : Nat) :
    (combine first rest).safe k early late g ↔
    ∀ r ∈ first :: rest, r.safe k early late g := by
  induction rest
  all_goals simp [combine] at *
  case' cons _ _ ih => rw [and_left_comm, ← ih]
  dsimp only [Row.safe, forecast, meet, Margin.Meets]
  simp only [Int.sub_eq_add_neg, ← Int.min_add_right, Int.le_min,
    and_assoc, and_comm, and_left_comm]

theorem range {first : Row} {rest : List Row} {h s a b : Int}
    (checked : combine first rest = ⟨⟨h, s⟩, ⟨a, b⟩⟩) (k early late g : Nat) :
    (∀ r ∈ first :: rest, r.safe k early late g) ↔
      (g : Int) ≤ h ∧ (g : Int) + early ≤ a ∧ (g : Int) ≤ s + late ∧
      (g : Int) ≤ b + k := by
  rw [← combine_safe, checked]
  dsimp only [Row.safe, forecast, Margin.Meets]
  omega

end Pinwheel.Timing.Cut
