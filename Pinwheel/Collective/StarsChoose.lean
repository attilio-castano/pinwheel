import Pinwheel.Collective.StarsBudget

/-! Find the shortest wide rows at each feasible row count. Compare all
counts using the compulsory or the optional price. -/
namespace Pinwheel.Collective.Stars

variable {u v m n a b d : Nat} {i j k : Int} {w xs ys : List Nat} {s t : Nat} {opt : Bool} {rs : List (Row n)} {x : Name}

def tier (opt : Bool) (w : List Nat) := if opt then peak w else w.length

def places (opt : Bool) (w : List Nat) := number w (tier opt w)

def preference (opt : Bool) (s : Nat) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let current := preference opt s n
    let next := design s (n+1)
    if places opt next ≤ places opt current then current else next

def offer (opt : Bool) (s : Nat) := preference opt s (s/3)

def limit (opt : Bool) (s : Nat) := places opt (offer opt s)

theorem fits_preference (h : n ≤ s/3) : FitsBudget s (preference opt s n) := by
  induction n
  · exact (design_cost (Nat.zero_le (s/3))).1
  rename_i n ih
  rw [preference]
  split
  · exact ih (by omega)
  exact (design_cost h).1

theorem ready : FitsBudget s (offer opt s) := by
  exact fits_preference (Nat.le_refl _)

theorem optimal_design (e : m ≤ n) :
    places opt (design s m) ≤ places opt (preference opt s n) := by
  induction n generalizing m
  · rw [show m = 0 by omega]
    exact Nat.le_refl _
  rename_i n ih
  rw [preference]
  rcases Nat.eq_or_lt_of_le e with rfl|z
  · split <;> omega
  have := ih (Nat.le_of_lt_succ z)
  split <;> omega

theorem optimal_width (h : FitsBudget s w) :
    places opt w ≤ places opt (design s w.length) := by
  have z := choose_widths h.2
  cases opt
  · simp only [places,tier,Bool.false_eq_true,↓reduceIte,(design_cost h.count).2]
    exact z _
  exact z.compare

theorem optimal (h : FitsBudget s w) : places opt w ≤ limit opt s := by
  exact Nat.le_trans (optimal_width h) (optimal_design h.count)

end Pinwheel.Collective.Stars
