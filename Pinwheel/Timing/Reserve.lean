import Pinwheel.Timing.Closure

/-! How much common reserve can independent repairs provide? Each endpoint
has one pair of minima over its cases and a single choice across those
cases. Assume each repair has the stated net effect even after the other
repairs. There is no shared placement or resource constraint in this model. -/

namespace Pinwheel.Timing.Reserve

open Pinwheel.Timing.Closure

/-- The hardest endpoint pairs suffice when every pin has the same options. -/
structure Basis (hard allPins : List Margin) : Prop where
  subset : hard ⊆ allPins
  covers : ∀ p ∈ allPins, ∃ h ∈ hard, h.hold ≤ p.hold ∧ h.setup ≤ p.setup

def attainable (allowed : Effect → Prop) (g : Nat) (pins : List Margin) : Prop :=
  ∀ p ∈ pins, ∃ e, allowed e ∧ ∀ x, e.Covers p x → x.Meets g

theorem Basis.iff {hard allPins : List Margin} (b : Basis hard allPins)
    (allowed : Effect → Prop) (g : Nat) :
    attainable allowed g allPins ↔ attainable allowed g hard := by
  refine ⟨fun h p m => h p (b.subset m), fun h p m => ?_⟩
  obtain ⟨q, hq, early, late⟩ := b.covers p m
  obtain ⟨e, he, valid⟩ := h q hq
  refine ⟨e, he, fun x ⟨a, z⟩ => valid x ⟨?_, ?_⟩⟩
  all_goals omega

/-- Both extrema can come from different cases. -/
def worst (value : Margin → Int) (first : Margin) : List Margin → Int
  | [] => value first
  | p :: ps => min (value p) (worst value first ps)

theorem worst_iff (allowed : Effect → Prop) (value : Margin → Int) (g : Nat)
    (exactAt : ∀ p, (g : Int) ≤ value p ↔ ∃ e, allowed e ∧ ∀ x, e.Covers p x → x.Meets g)
    (first : Margin) (rest : List Margin) :
    (g : Int) ≤ worst value first rest ↔ attainable allowed g (first :: rest) := by
  induction rest
  all_goals simp_all [worst, Int.le_min, attainable, and_left_comm]

/-- Doing nothing is always an option. A negative bound precludes even zero reserve. -/
def best (p : Margin) : List Effect → Int
  | [] => min p.hold p.setup
  | e :: es => max (min (p.hold + e.early) (p.setup - e.late)) (best p es)

def listed (es : List Effect) (e : Effect) : Prop := e ∈ ⟨0, 0⟩ :: es

theorem best_iff (g : Nat) (p : Margin) (es : List Effect) :
    (g : Int) ≤ best p es ↔ ∃ e, listed es e ∧ ∀ x, e.Covers p x → x.Meets g := by
  induction es
  all_goals simp_all [best, listed, ← Margin.robust,
    Window.accepts_iff, Margin.window, or_left_comm]
  case' cons _ _ ih => rw [← ih]
  all_goals omega

/-- Even an ideal nonnegative integer delay must fit the setup budget. -/
def ideal (p : Margin) : Int := min p.setup ((p.hold + p.setup) / 2)

def delay (e : Effect) : Prop := ∃ d : Int, 0 ≤ d ∧ e = ⟨d, d⟩

theorem ideal_iff (g : Nat) (p : Margin) :
    (g : Int) ≤ ideal p ↔ ∃ e, delay e ∧ ∀ x, e.Covers p x → x.Meets g := by
  simp only [← Margin.robust, delay, ← exists_and_right, and_assoc]
  rw [exists_comm]
  simp [Window.feasible, ideal, Margin.window]
  omega

/-- Reduce the endpoint's complete case list before picking a cell. -/
def minima (first : Margin) (rest : List Margin) : Margin :=
  let w := joint 0 first rest
  ⟨-w.need, w.room⟩

theorem minima_window (first : Margin) (rest : List Margin) (g : Nat) :
    (minima first rest).window g = joint g first rest := by
  induction rest
  case' cons _ _ ih => rw [joint, ← ih]
  all_goals simp [minima, joint, Window.inter, Margin.window]
  omega

theorem minima_iff (first : Margin) (rest : List Margin) (g : Nat) (e : Effect) :
    (∀ x, e.Covers (minima first rest) x → x.Meets g) ↔
      ∀ m ∈ first :: rest, ∀ x, e.Covers m x → x.Meets g := by
  rw [← Margin.robust, minima_window, joint_robust]

/-- Both bounds are tight under the stated model. Tightness for the cell
list need not imply impossibility under a different placement or library. -/
theorem limits {first : Margin} {rest pins : List Margin}
    (b : Basis (first :: rest) pins) (es : List Effect) (g : Nat) :
    (attainable (listed es) g pins ↔ (g : Int) ≤ worst (fun p => best p es) first rest) ∧
    (attainable delay g pins ↔ (g : Int) ≤ worst ideal first rest) := by
  rw [b.iff, b.iff, worst_iff (listed es) _ g (fun p => best_iff g p es),
    worst_iff delay _ g (ideal_iff g)]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- One retained point and other measured points no harder in either coordinate. -/
structure Group where
  first : Margin
  rest : List Margin

def Group.check (s : Group) : Bool :=
  s.rest.all fun p => decide (s.first.hold ≤ p.hold ∧ s.first.setup ≤ p.setup)

def flatten (gs : List Group) : List Margin := gs.flatMap (fun g => g.first :: g.rest)

theorem basis {gs : List Group} (checked : gs.all Group.check = true) :
    Basis (gs.map Group.first) (flatten gs) := by
  constructor
  · exact fun _ m => (List.mem_map.mp m).elim fun g ⟨hg, eq⟩ =>
      List.mem_flatMap.mpr ⟨g, hg, List.mem_cons.mpr (.inl eq.symm)⟩
  intro p hp
  obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp hp
  refine ⟨g.first, List.mem_map_of_mem hg, ?_⟩
  rcases List.mem_cons.mp hm with rfl | tail
  · exact ⟨Int.le_refl _, Int.le_refl _⟩
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked g hg) p tail)

end Pinwheel.Timing.Reserve
