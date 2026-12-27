import Std

/-! Timing windows for a fixed design and a specified set of corners.

Times are signed integers in a common unit (fs for screening). Hold is earliest arrival minus
required time. Setup is required time minus latest arrival. Those extrema
may belong to different paths. A delay interval bounds *net* changes at
the endpoint, including any change in clock arrival or checking arcs.
Only an ideal insertion with everything else fixed can use a cell delay
directly. Extraction, coverage and these bounds are external premises. -/

namespace Pinwheel.Timing.Closure

structure Margin where
  hold : Int
  setup : Int
  deriving BEq, Repr

/-- Lower bound on hold gain and upper bound on setup cost. -/
structure Effect where
  early : Int
  late : Int
  deriving BEq, Repr

def Effect.Covers (e : Effect) (before after : Margin) : Prop :=
  before.hold + e.early ≤ after.hold ∧ before.setup - e.late ≤ after.setup

def Margin.Meets (m : Margin) (guard : Nat) : Prop :=
  guard ≤ m.hold ∧ guard ≤ m.setup

/-- An empty interval is a useful infeasibility witness. -/
structure Window where
  need : Int
  room : Int
  deriving BEq, Repr

def Margin.window (m : Margin) (guard : Nat) : Window :=
  ⟨guard - m.hold, m.setup - guard⟩

def Window.accepts (w : Window) (e : Effect) : Bool :=
  decide (w.need ≤ e.early ∧ e.late ≤ w.room)

theorem Window.accepts_iff (w : Window) (e : Effect) :
    w.accepts e = true ↔ w.need ≤ e.early ∧ e.late ≤ w.room :=
  decide_eq_true_iff

def Window.inter (a b : Window) : Window :=
  ⟨max a.need b.need, min a.room b.room⟩

/-- Exact for the specified rectangular set of possible net changes. A
rejected bound can be pessimistic about one particular implementation. -/
theorem Margin.robust (m : Margin) (guard : Nat) (e : Effect) :
    (m.window guard).accepts e = true ↔
      ∀ after, e.Covers m after → after.Meets guard := by
  simp only [Window.accepts_iff, window, Effect.Covers, Meets]
  refine ⟨fun _ _ _ => ?_, fun h => ?_⟩
  · omega
  specialize h ⟨m.hold + e.early, m.setup - e.late⟩ ⟨Int.le_refl _, Int.le_refl _⟩
  dsimp only at h
  omega

theorem Window.inter_accepts (a b : Window) (e : Effect) :
    (a.inter b).accepts e = true ↔ a.accepts e = true ∧ b.accepts e = true := by
  simp only [accepts_iff, inter, Int.max_le, Int.le_min, and_assoc, and_left_comm]

/-- Force at least one case. The caller checks the intended corner inventory. -/
def joint (guard : Nat) (first : Margin) : List Margin → Window
  | [] => first.window guard
  | m :: rest => (m.window guard).inter (joint guard first rest)

/-- The checker may combine unrelated controlling paths and different corners. -/
theorem joint_robust (guard : Nat) (first : Margin) (rest : List Margin) (e : Effect) :
    (joint guard first rest).accepts e = true ↔
      ∀ m ∈ first :: rest, ∀ after, e.Covers m after → after.Meets guard := by
  induction rest
  all_goals simp_all [joint, Window.inter_accepts, Margin.robust, and_left_comm]

/-- With a single ideal nonnegative delay on every path entering D, rejection
excludes every amount of that delay, even an arbitrarily fine choice. -/
theorem Window.feasible (w : Window) :
    (∃ d : Int, 0 ≤ d ∧ w.accepts ⟨d, d⟩ = true) ↔ max 0 w.need ≤ w.room := by
  simp only [accepts_iff]
  exact ⟨fun ⟨_, hp, hn, hr⟩ => Int.le_trans (Int.max_le.mpr ⟨hp, hn⟩) hr,
    fun h => ⟨_, Int.le_max_left _ _, Int.le_max_right _ _, h⟩⟩

/-- Try cells in preference order. The list fixes the scope of a rejection. -/
def Window.choose (w : Window) (effect : α → Effect) (cells : List α) : Option α :=
  cells.find? (fun c => w.accepts (effect c))

theorem Window.no_choice (w : Window) (effect : α → Effect) (cells : List α) :
    w.choose effect cells = none ↔ ∀ c ∈ cells, w.accepts (effect c) ≠ true := by
  simp [choose, List.find?_eq_none]


theorem choice_robust (guard : Nat) (first : Margin) (rest : List Margin) (effect : α → Effect)
    (cells : List α) (c : α)
    (selected : (joint guard first rest).choose effect cells = some c) :
    c ∈ cells ∧ ∀ m ∈ first :: rest, ∀ after, (effect c).Covers m after → after.Meets guard :=
  ⟨List.mem_of_find?_eq_some selected,
    (joint_robust guard first rest (effect c)).mp
      (List.find?_some (p := fun x => (joint guard first rest).accepts (effect x)) selected)⟩

/-- A phase adjustment adds the same offset to both clock edges at one
register. All other terms (derates, slew, CRPR, uncertainty, data path and
library check) are held fixed in the supplied slack. -/
structure HoldPath (α : Type) where
  launch : α
  capture : α
  slack : Int

def HoldPath.rephase (p : HoldPath α) (offset : α → Int) : Int :=
  p.slack + offset p.launch - offset p.capture

theorem HoldPath.self (p : HoldPath α) (same : p.launch = p.capture) (offset : α → Int) :
    p.rephase offset = p.slack := by
  simp [rephase, same]

/-- A single failing self-loop refutes a skew-only solution for the whole list. -/
theorem no_rephasing (paths : List (HoldPath α)) (p : HoldPath α)
    (mem : p ∈ paths) (same : p.launch = p.capture) (bad : p.slack < 0) :
    ¬ ∃ offset, ∀ q ∈ paths, 0 ≤ q.rephase offset :=
  fun ⟨offset, meets⟩ => (Int.not_le.mpr bad) ((p.self same offset) ▸ meets p mem)

end Pinwheel.Timing.Closure
