import Init

/-! What can a fixed set of binary level tests distinguish?
Each row in a chain may only add highs. Count those visible to the reader. -/
namespace Pinwheel.Collective.Sensor

namespace Chain

variable {X : Type} {f g : X → Bool} {ts : List X}

def weight (f : X → Bool) (ts : List X) :=
  (ts.filter f).length

def Increases (f g : X → Bool) : Prop :=
  ∀ t, f t = true → g t = true

private theorem compare (inc : Increases f g) :
    ts.map f = ts.map g ∧ weight f ts = weight g ts ∨ weight f ts < weight g ts := by
  induction ts
  · exact Or.inl ⟨rfl, rfl⟩
  rename_i t ts ih
  specialize inc t
  cases a : f t <;> cases b : g t <;> simp [weight, a, b] at *
  all_goals first | exact ih | omega

/-- Distinguishing n + 1 nested signals requires n fixed reads, even if
their spacing and the final decoder are completely unconstrained. -/
theorem capacity (test : Nat → X → Bool) (xs : List X) (n : Nat)
    (up : ∀ i, i < n → Increases (test i) (test (i+1)))
    (diff : ∀ i, i < n → xs.map (test i) ≠ xs.map (test (i+1))) :
    n ≤ xs.length := by
  have bound : n ≤ weight (test n) xs := by
    induction n
    · exact Nat.zero_le _
    rename_i n ih
    have lt := (compare (ts := xs) (up n (by omega))).resolve_left fun h => diff n (by omega) h.1
    exact Nat.lt_of_le_of_lt (ih (fun i hi => up i (by omega)) (fun i hi => diff i (by omega))) lt
  exact Nat.le_trans bound (List.length_filter_le _ _)

end Chain

inductive Label
  | odd | even | b32 | a64
  deriving DecidableEq, Repr

open Label

/-- Pre-edge PD_SCK beginning at rise 25. -/
def level : Label → Nat → Bool
  | odd, t => decide (t < 3)
  | even, t => decide (t < 5)
  | b32, t => decide (t < 8 ∨ 12 ≤ t ∧ t < 15)
  | a64, t => decide (t < 8 ∨ 12 ≤ t ∧ t < 20 ∨ 24 ≤ t ∧ t < 27)

def delayed (x : Label) (δ t : Nat) : Bool := decide (δ ≤ t) && level x (t-δ)

def Distinct {α : Type} (word : Label → α) : Prop :=
  ∀ x y, word x = word y → x = y

private def label : Nat → Label
  | 0 => odd
  | 1 => even
  | 2 => b32
  | _ => a64

theorem fixed (ts : List Nat) (ok : Distinct fun x => ts.map (level x)) : 3 ≤ ts.length := by
  apply Chain.capacity (fun i => level (label i))
  · intro i lt t
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [label, level] <;> omega
  intro i lt same
  have h := ok _ _ same
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl <;> contradiction

/-- The second query is allowed to depend on the first reply. -/
def adaptive (t : Nat) (next : Bool → Nat) (x : Label) :=
  (level x t, level x (next (level x t)))

/-- Two chronological queries do not suffice even with feedback. -/
theorem ordered (t : Nat) (next : Bool → Nat) (later : ∀ b, t ≤ next b) :
    ¬Distinct (adaptive t next) := by
  intro ok
  by_cases first : t < 5
  · have eb := mt (ok even b32) (by decide)
    have ba := mt (ok b32 a64) (by decide)
    simp [adaptive, level, first, show t < 8 by omega] at eb ba
    grind
  have h := mt (ok odd even) (by decide)
  specialize later false
  simp [adaptive, level, show ¬ t < 3 by omega, first, show ¬ next false < 3 by omega,
    show ¬ next false < 5 by omega] at h

/-- If replay permits going back in time, two questions suffice. -/
theorem rewind : Distinct (adaptive 6 (fun b => if b then 17 else 4)) := by
  intro x y
  cases x <;> cases y <;> decide +kernel

end Pinwheel.Collective.Sensor
