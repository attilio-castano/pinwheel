import Pinwheel.Collective.Ring

/-! A low symbol or two at the start of one turn. These two
changes are the only departures from the high orbit needed
for programming the two rows. -/
namespace Pinwheel.Collective.Feedback.Ring

open Cycle PairClock

variable {m j n : Nat}

def A (m : Nat) := false :: on (2*m+2)
def J (m : Nat) := false :: false :: on (2*m+1)
def down (m j : Nat) := if j = 0 then m else j-1

private def early (x : Nat) : Joint := ⟨3, x, false, false, true, false⟩
private def late (x : Nat) : Joint := ⟨5, x, true, false, false, false⟩

private theorem forget (m x : Nat) : one m (late x) = one m (dark x) := rfl

private theorem early_end {m : Nat} (h : 0 < m) :
    zero m (L 0) = early (8*m+1) := by
  simp [zero, early, L, period, symbol, advance, tick, c, e, Profile.releases]
  omega

private theorem early_step (m j : Nat) : zero m (L (j+1)) = early (8*j+6) := by
  simp [zero, early, L, symbol, advance, tick, c, e, Profile.releases]
  omega

private theorem later (m x : Nat) (b : Bool) (h : 2 ≤ x) :
    symbol (period m) (early (x+4)) b = late x := by
  cases b <;> simp [early, late, symbol, advance, tick, c, e, Profile.releases]
  all_goals omega

private theorem depart (h : 0 < m) (j : Nat) (b : Bool) :
    symbol (period m) (zero m (L j)) b =
      late (if j = 0 then 8*(m-1)+5 else 8*(j-1)+2) := by
  cases j
  · rw [early_end h, if_pos rfl, show 8*m+1 = 8*(m-1)+5+4 by omega,
      later _ _ _ (by omega)]
  rename_i j
  rw [early_step, if_neg (by omega), Nat.add_sub_cancel, later _ _ _ (by omega)]

private theorem forget_high (m x : Nat) (h : 0 < n) :
    high m (late x) n = high m (dark x) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [next, next, forget]

theorem approach (h : 0 < m) (bound : j ≤ m) :
    high m (zero m (L j)) (2*m+1) = R m (down m j) := by
  rw [next, one, depart h, forget_high _ _ (by omega)]
  cases j
  · rw [if_pos rfl, show 2*m = 2*(m-1)+2 by omega, add, travel _ _ _ (by decide),
      stop5, down, if_pos rfl, R, if_pos rfl]
  rename_i j
  rw [down, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
  rw [show 2*m = 2*j+(2*(m-(j+1))+2) by omega, add, travel _ _ _ (by decide),
    next, stop2, last, descend _ (Nat.sub_le _ _), show m-(m-(j+1)) = j+1 by omega, left,
    R, if_neg (by omega)]

theorem lead (m : Nat) (s : Joint) (w : List Bool) :
    drive m s (false :: w) = drive m (zero m s) w := rfl

theorem afterA (m : Nat) (s : Joint) :
    drive m s (A m) = high m (zero m s) (2*m+2) := by
  rw [A, lead, ← high]

theorem afterJ (m : Nat) (s : Joint) :
    drive m s (J m) = high m (zero m (zero m s)) (2*m+1) := by
  rw [J, lead, lead, ← high]

theorem A_left (h : 0 < m) (bound : j ≤ m) :
    drive m (L j) (A m) = L (down m j) := by
  rw [afterA, last, approach h bound, edge_R]

theorem J_left (h : 0 < m) (bound : j ≤ m) :
    drive m (L j) (J m) = L (down m j) := by
  have eq : zero m (zero m (L j)) = one m (zero m (L j)) := by
    rw [zero, one, depart h, depart h]
  rw [afterJ, eq, ← next, ← afterA]
  exact A_left h bound

theorem A_right (bound : j ≤ m) :
    drive m (R m j) (A m) = R m j := by
  rw [afterA, event_R, rewind bound]

theorem J_right (h : 0 < m) (bound : j ≤ m) :
    drive m (R m j) (J m) = R m (down m j) := by
  rw [afterJ, event_R, approach h bound]

private theorem next_gap (m : Nat) : one m (zero m gap) = dark (8*m+2) := by
  rfl

theorem A_gap (m : Nat) : drive m gap (A m) = L m := by
  rw [afterA, next, next_gap, last, travel _ _ _ (by decide), stop2]

private def pause (x : Nat) : Joint := ⟨4, x, false, false, false, false⟩
private def stalled (x : Nat) : Joint := ⟨0, x, true, false, true, false⟩

private theorem second (m : Nat) : zero (m+1) (zero (m+1) gap) = pause (8*m+7) := by
  rw [quiet_gap]
  simp [zero, pause, symbol, advance, tick, c, e, Profile.releases, period]
  omega

private theorem after_pause (m j : Nat) : one m (pause (8*j+7)) = stalled (8*j+3) := by
  simp [one, pause, stalled, symbol, advance, tick, c, e, Profile.releases]

private theorem restart_pause (m j : Nat) :
    one m (stalled (8*(j+1)+3)) = dark (8*j+7) := by
  simp [one, stalled, dark, symbol, advance, tick, c, e, Profile.releases]
  omega

private theorem enter_gap (m : Nat) :
    one m (stalled 3) = ⟨0, 0, false, true, false, false⟩ := rfl

private theorem exit_gap (m : Nat) :
    one m ⟨0, 0, false, true, false, false⟩ = dark 0 := rfl

private theorem reach_top (m j : Nat) :
    high m (stalled (8*j+3)) (2*j+2) = dark 0 := by
  cases j
  · rw [Nat.mul_zero, next, last, none, enter_gap, exit_gap]
  rename_i j
  rw [Nat.mul_succ 2, next, restart_pause, add m (2*j) 3, travel _ _ _ (by decide), stop7]

theorem J_gap (h : 0 < m) : drive m gap (J m) = R m m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  rw [afterJ, second, Nat.mul_succ, next, after_pause, reach_top, R, if_pos rfl]

end Pinwheel.Collective.Feedback.Ring
