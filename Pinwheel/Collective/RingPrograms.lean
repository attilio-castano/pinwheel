import Pinwheel.Collective.RingCuts

/-! Build two independent rotations, a single exchange and a
map with one fewer image using only the two disturbances A and J.
All five choices have the same duration. -/
namespace Pinwheel.Collective.Feedback.Ring

open Cycle PairClock

def B (m : Nat) := on (2*m+2) ++ A m
def T (m : Nat) := on (2*m+1) ++ J m
def M (m : Nat) := on (2*m+1) ++ A m

variable {m j : Nat}

theorem join (m : Nat) (s : Joint) (x y : List Bool) :
    drive m s (x ++ y) = drive m (drive m s x) y :=
  PairClock.append _ _ _ _

theorem spin (m n : Nat) (s : Joint) (w : List Bool) :
    drive m s (on n ++ w) = drive m (high m s n) w := join _ _ _ _

theorem B_left (bound : j ≤ m) : drive m (L j) (B m) = R m j := by
  rw [B, spin, rewind bound, A_right bound]

theorem B_right (h : 0 < m) (bound : j ≤ m) : drive m (R m j) (B m) = L j := by
  rw [B, spin, next, edge_R, preceding bound]
  by_cases top : j = m
  · subst j; rw [if_pos rfl, A_gap]
  rw [if_neg top, A_left h (by omega), down, if_neg (by omega), Nat.add_sub_cancel]

theorem T_left (h : 0 < m) (bound : j ≤ m) :
    drive m (L j) (T m) = if j = m then R m j else L j := by
  rw [T, spin, preceding bound]
  by_cases top : j = m
  · subst j; rw [if_pos rfl, if_pos rfl, J_gap h]
  rw [if_neg top, if_neg top, J_left h (by omega), down, if_neg (by omega), Nat.add_sub_cancel]

theorem T_right (h : 0 < m) (bound : j ≤ m) :
    drive m (R m j) (T m) = if j = m then L j else R m j := by
  rw [T, spin, priorR bound]
  by_cases top : j = m
  · subst j; rw [if_pos rfl, if_pos rfl, J_left h (by omega), down, if_pos rfl]
  rw [if_neg top, if_neg top, J_right h (by omega), down, if_neg (by omega), Nat.add_sub_cancel]

theorem M_left (h : 0 < m) (bound : j ≤ m) :
    drive m (L j) (M m) = L j := by
  rw [M, spin, preceding bound]
  by_cases top : j = m
  · subst j; rw [if_pos rfl, A_gap]
  rw [if_neg top, A_left h (by omega), down, if_neg (by omega), Nat.add_sub_cancel]

theorem M_right (h : 0 < m) (bound : j ≤ m) :
    drive m (R m j) (M m) = if j = m then L m else R m (j+1) := by
  rw [M, spin, priorR bound]
  by_cases top : j = m
  · subst j; rw [if_pos rfl, if_pos rfl, A_left h (by omega), down, if_pos rfl]
  rw [if_neg top, if_neg top, A_right (by omega)]

/-- One data position per row. Each owner can leave the other
row's position high. The shared line then carries both choices. -/
def part (m : Nat) (l : Bool) := (!l) :: on (2*m+1)
def partR (m : Nat) (r : Bool) := (!r) :: on (2*m+2)
def motion (m : Nat) (l r : Bool) := part m l ++ partR m r ++ A m ++ B m

def idx (m j : Nat) (b : Bool) := if b then down m j else j

variable {l r : Bool}

theorem smaller (h : j ≤ m) (b : Bool) : idx m j b ≤ m := by
  unfold idx down
  grind

theorem part_left (h : 0 < m) (bound : j ≤ m) (b : Bool) :
    drive m (L j) (part m b) = R m (idx m j b) := by
  cases b
  · rw [show part m false = on (2*m+2) by rfl, ← high, rewind bound]; rfl
  rw [show part m true = false :: on (2*m+1) by rfl, lead, ← high, approach h bound]
  rfl

theorem part_right (m j : Nat) (b : Bool) :
    drive m (R m j) (part m b) = high m (R m j) (2*m+2) := by
  rw [next, edge_R]
  cases b
  · rw [show part m false = on (2*m+2) by rfl, ← high, next, edge_R]
  rw [show part m true = false :: on (2*m+1) by rfl, lead, ← high, event_R]

theorem partR_right (bound : j ≤ m) (b : Bool) :
    drive m (R m j) (partR m b) = R m j := by
  cases b
  · rw [show partR m false = on (width m) by rfl, ← high, lapR bound]
  exact A_right bound

theorem motion_left (h : 0 < m) (bound : j ≤ m) (l r : Bool) :
    drive m (L j) (motion m l r) = L (idx m j l) := by
  rw [motion, join, join, join, part_left h bound, partR_right (smaller bound l),
    A_right (smaller bound l), B_right h (smaller bound l)]

theorem motion_right (h : 0 < m) (bound : j ≤ m) (l r : Bool) :
    drive m (R m j) (motion m l r) = R m (idx m j r) := by
  rw [motion, join, join, join, part_right]
  have flip := B_right h bound
  rw [B, spin] at flip
  cases r
  · rw [show partR m false = on (width m) by rfl, ← high, ← add, Nat.add_comm, add,
      lapR bound, flip, B_left bound]; rfl
  have le : down m j ≤ m := smaller bound true
  rw [show partR m true = A m by rfl, flip, A_left h bound, B_left le]
  rfl

@[simp] theorem lenA (m : Nat) : (A m).length = width m := by
  simp [A, on, width]

@[simp] theorem lenJ (m : Nat) : (J m).length = width m := by
  simp [J, on, width]

@[simp] theorem lenB (m : Nat) : (B m).length = 2*m+2 + width m := by
  simp [B, on]

@[simp] theorem lenPart (m : Nat) (b : Bool) : (part m b).length = 2*m+2 := by
  simp [part, on]

@[simp] theorem lenPartR (m : Nat) (b : Bool) : (partR m b).length = width m := by
  simp [partR, on, width]

@[simp] theorem same (w : List Bool) : mask w w = w := by
  simp [mask, List.zipWith_self]

theorem combine (m : Nat) (l r : Bool) :
    mask (motion m l false) (motion m false r) = motion m l r := by
  unfold motion mask
  rw [List.zipWith_append (by simp), List.zipWith_append (by simp),
    List.zipWith_append (by simp)]
  simp [part, partR, List.zipWith_self]

inductive Command
  | shift (left right : Bool)
  | swap
  | merge
  deriving DecidableEq, Repr

def code (m : Nat) : Command → List Bool
  | .shift l r => motion m l r
  | .swap => on (3*width m) ++ T m
  | .merge => on (3*width m) ++ M m

theorem size (m : Nat) (op : Command) : (code m op).length = 5*width m - 2 := by
  cases op <;> simp [code, motion, T, M, on]
  all_goals unfold width; omega

theorem turns {s : Joint} (once : high m s (width m) = s) (n : Nat) :
    high m s (n*width m) = s := by
  induction n
  · simp
  rename_i n ih
  rw [Nat.succ_mul, add, ih, once]

abbrev IndexAt (m : Nat) := Fin (m+1)
abbrev Place (m : Nat) := Bool × IndexAt m

def point (p : Place m) := if p.1 then R m p.2.val else L p.2.val

def dec (j : IndexAt m) (b : Bool) : IndexAt m :=
  ⟨idx m j.val b, Nat.lt_succ_of_le (smaller (Nat.le_of_lt_succ j.isLt) b)⟩

def top (m : Nat) : IndexAt m := ⟨m, Nat.lt_succ_self _⟩

def move (p : Place m) : Command → Place m
  | .shift l r => (p.1, dec p.2 (if p.1 then r else l))
  | .swap => (if p.2.val = m then !p.1 else p.1, p.2)
  | .merge => if p.1 then
      if h : p.2.val = m then (false, top m)
      else (true, ⟨p.2.val+1, by omega⟩)
    else p

theorem correct (h : 0 < m) (p : Place m) (op : Command) :
    drive m (point p) (code m op) = point (move p op) := by
  obtain ⟨side, j⟩ := p
  have bound := Nat.le_of_lt_succ j.isLt
  cases side <;> cases op
  all_goals simp [code, point, move, dec, spin, turns (lapL bound), turns (lapR bound),
    motion_left h bound, motion_right h bound, T_left h bound, T_right h bound,
    M_left h bound, M_right h bound, top]
  by_cases eq : j.val = m <;> simp [eq]

def frame (m : Nat) (op : Command) := code m op ++ on (width m)

@[simp] theorem frame_size (m : Nat) (op : Command) :
    (frame m op).length = 6*width m - 2 := by
  rw [frame, List.length_append, size, on, List.length_replicate]
  unfold width
  omega

theorem lap (p : Place m) : high m (point p) (width m) = point p := by
  have bound := Nat.le_of_lt_succ p.2.isLt
  unfold point
  split
  · exact lapR bound
  exact lapL bound

theorem frame_correct (h : 0 < m) (p : Place m) (op : Command) :
    drive m (point p) (frame m op) = point (move p op) := by
  rw [frame, join, correct h, ← high, lap]

theorem private_turns (m : Nat) (l r : Bool) :
    mask (frame m (.shift l false)) (frame m (.shift false r)) =
      frame m (.shift l r) := by
  rw [frame, frame, frame, mask, List.zipWith_append (by simp [size]), ← mask,
    ← mask, same, code, code, code, combine]

def start (m : Nat) : Place m := (false, top m)

def program (m : Nat) (ops : List Command) := on (2*m+2) ++ ops.flatMap (frame m)

theorem compute (h : 0 < m) (p : Place m) (ops : List Command) :
    drive m (point p) (ops.flatMap (frame m)) = point (ops.foldl move p) := by
  induction ops generalizing p
  · rfl
  rename_i op ops ih
  rw [List.flatMap_cons, join, frame_correct h, ih, List.foldl_cons]

theorem run (h : 0 < m) (ops : List Command) :
    drive m first (program m ops) = point (ops.foldl move (start m)) := by
  rw [program, spin, seed]
  exact compute h (start m) ops

theorem clocks (m : Nat) (ops : List Command) :
    (ops.flatMap (frame m)).length = (6*width m-2)*ops.length := by
  induction ops
  · simp
  rename_i op ops ih
  rw [List.flatMap_cons, List.length_append, frame_size, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem tx_length (m : Nat) (ops : List Command) :
    (true :: program m ops).length = width m + (6*width m-2)*ops.length := by
  rw [program, List.length_cons, List.length_append, on, List.length_replicate, clocks]
  unfold width
  omega

end Pinwheel.Collective.Feedback.Ring
