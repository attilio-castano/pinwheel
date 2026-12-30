import Pinwheel.Collective.PairClock

/-! A family of feedback orbits. There are two rows of m+1
represented states and one spare position. One symbol is three
copies of the data level and a low boundary. -/
namespace Pinwheel.Collective.Feedback.Ring

open Cycle PairClock

def period (m : Nat) := 8*m + 3
def width (m : Nat) := 2*m + 3

def L (j : Nat) : Joint := ⟨1, 8*j+2, true, false, true, false⟩
def dark (x : Nat) : Joint := ⟨5, x, false, false, false, false⟩
def R (m j : Nat) := if j = m then dark 0 else dark (8*j+6)
def gap : Joint := ⟨0, 0, false, false, false, false⟩

def drive (m : Nat) (s : Joint) (w : List Bool) := execute (period m) s w
def high (m : Nat) (s : Joint) (n : Nat) := drive m s (on n)
def one (m : Nat) (s : Joint) := symbol (period m) s true
def zero (m : Nat) (s : Joint) := symbol (period m) s false

variable {i j m n : Nat}

@[simp] theorem none (m : Nat) (s : Joint) : high m s 0 = s := rfl

theorem next (m n : Nat) (s : Joint) : high m s (n+1) = high m (one m s) n := rfl

theorem add (m x y : Nat) (s : Joint) :
    high m s (x+y) = high m (high m s x) y := by
  unfold high drive on
  rw [← List.replicate_append_replicate, PairClock.append]

theorem last (m n : Nat) (s : Joint) : high m s (n+1) = one m (high m s n) := by
  rw [add]
  rfl

theorem left (m j : Nat) : one m (L (j+1)) = dark (8*j+6) := by
  simp [one, symbol, advance, tick, c, e, Profile.releases, dark, L]
  omega

theorem right (m j : Nat) : one m (dark (8*j+6)) = L j := by
  simp [one, symbol, advance, tick, c, e, Profile.releases, dark, L]

@[simp] theorem left_end (m : Nat) : one m (L 0) = gap := rfl

@[simp] theorem across (m : Nat) : one m gap = dark 0 := rfl

@[simp] theorem restart (m : Nat) : one m (dark 0) = L m := rfl

theorem begin (m : Nat) : one m first = dark (8*m+2) := rfl

theorem quiet_gap (m : Nat) : zero m gap = ⟨2, 0, true, false, true, false⟩ := rfl

theorem dark_zero (m j : Nat) : zero m (dark (8*j+6)) = L j := by
  simp [zero, symbol, advance, tick, c, e, Profile.releases, dark, L]

@[simp] theorem dark_end (m : Nat) : zero m (dark 0) = L m := rfl

theorem edge_R (m j : Nat) : one m (R m j) = L j := by
  unfold R
  split
  · subst j; rfl
  exact right m j

theorem event_R (m j : Nat) : zero m (R m j) = L j := by
  unfold R
  split
  · subst j; rfl
  exact dark_zero m j

theorem descend (m : Nat) (h : n ≤ j) : high m (L j) (2*n) = L (j-n) := by
  induction n generalizing j
  · rfl
  rename_i n ih
  cases j
  · omega
  rw [Nat.mul_succ, next, next, left, right, Nat.succ_sub_succ]
  exact ih (by omega)

theorem rewind (h : j ≤ m) : high m (L j) (2*m+2) = R m j := by
  rw [show 2*m+2 = 2*j+(2*(m-j)+2) by omega, add, descend m (Nat.le_refl j), Nat.sub_self,
    next, left_end, next, across, R]
  by_cases eq : j = m
  · simp [eq]
  rw [if_neg eq, show 2*(m-j) = 2*(m-(j+1))+1+1 by omega, next, restart, last,
    descend m (Nat.sub_le _ _), show m-(m-(j+1)) = j+1 by omega, left]

theorem lapL (h : j ≤ m) : high m (L j) (width m) = L j := by
  rw [width, last, rewind h, edge_R]

theorem lapR (h : j ≤ m) : high m (R m j) (width m) = R m j := by
  rw [width, next, edge_R, rewind h]

theorem lapGap (m : Nat) : high m gap (width m) = gap := by
  rw [width, next, across, next, restart, last, descend m (Nat.le_refl _), Nat.sub_self, left_end]

theorem preceding (h : j ≤ m) :
    high m (L j) (2*m+1) = if j = m then gap else L (j+1) := by
  by_cases top : j = m
  · subst j; rw [last, descend m (Nat.le_refl _), Nat.sub_self, if_pos rfl, left_end]
  rw [if_neg top, show 2*m+1 = 2*j+(2*(m-(j+1))+3) by omega, add,
    descend m (Nat.le_refl j), Nat.sub_self, next, left_end, next, across, next, restart,
    descend m (Nat.sub_le _ _), show m-(m-(j+1)) = j+1 by omega]

theorem priorR (h : j ≤ m) :
    high m (R m j) (2*m+1) = if j = m then L 0 else R m (j+1) := by
  by_cases top : j = m
  · subst j; rw [next, edge_R, descend m (Nat.le_refl _), Nat.sub_self, if_pos rfl]
  have step : one m (L (j+1)) = R m j := by rw [left, R, if_neg top]
  rw [if_neg top, ← step, ← next, rewind (show j+1 ≤ m by omega)]

def bright (x : Nat) : Joint := ⟨1, x, true, false, true, false⟩

theorem dark2 (m x : Nat) : one m (dark (x+8)) = bright (x+4) := by
  simp [one, dark, bright, symbol, advance, tick, c, e, Profile.releases]

theorem bright2 (m x : Nat) (h : 2 ≤ x) : one m (bright (x+4)) = dark x := by
  simp [one, dark, bright, symbol, advance, tick, c, e, Profile.releases]
  omega

theorem travel (m n x : Nat) (h : 2 ≤ x) : high m (dark (8*n+x)) (2*n) = dark x := by
  induction n
  · simp
  rename_i n ih
  rw [Nat.mul_succ 2, show 8*(n+1)+x = 8*n+x+8 by omega, next, next, dark2,
    bright2 _ _ (by omega), ih]

@[simp] theorem stop2 (m : Nat) : one m (dark 2) = L m := rfl

private theorem stop5a (m : Nat) :
    one m (dark 5) = ⟨1, 1, true, false, true, true⟩ := rfl

private theorem stop5b (m : Nat) :
    one m ⟨1, 1, true, false, true, true⟩ = dark 0 := rfl

private theorem stop7a (m : Nat) : one m (dark 7) = bright 3 := rfl

private theorem stop7b (m : Nat) :
    one m (bright 3) = ⟨0, 0, false, true, false, false⟩ := rfl

private theorem stop7c (m : Nat) :
    one m ⟨0, 0, false, true, false, false⟩ = dark 0 := rfl

theorem stop5 (m : Nat) : high m (dark 5) 2 = dark 0 := by
  rw [next, last, none, stop5a, stop5b]

theorem stop7 (m : Nat) : high m (dark 7) 3 = dark 0 := by
  rw [next, next, last, none, stop7a, stop7b, stop7c]

theorem seed (m : Nat) : high m first (2*m+2) = L m := by
  rw [next, begin, last, travel _ _ _ (by decide), stop2]

end Pinwheel.Collective.Feedback.Ring
