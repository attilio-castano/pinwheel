import Pinwheel.Collective.RingPrograms
import Pinwheel.Collective.Transform

/-! Compile arbitrary functions of the represented state. Time is
bounded uniformly, including observation after every instruction.
A separate bound on TX length determines which programs fit. -/
namespace Pinwheel.Collective.Feedback.Ring

open Transform

variable {m n : Nat}

def Generated (m n : Nat) (f : Place m → Place m) :=
  ∃ ops : List Command, ops.length ≤ n ∧ ∀ p, ops.foldl move p = f p

theorem closed (m : Nat) : Closed (Generated m) where
  nil := ⟨[], Nat.le_refl _, fun _ => rfl⟩
  join := by
    rintro i j f g ⟨x, nx, ex⟩ ⟨y, ny, ey⟩
    refine ⟨x ++ y, by simpa using Nat.add_le_add nx ny, ?_⟩
    simp [List.foldl_append, ex, ey]
  pad := by
    rintro i j f ⟨w, hw, eq⟩ bound
    exact ⟨w, Nat.le_trans hw bound, eq⟩

def roll : Nat → IndexAt m → IndexAt m
  | 0, j => j
  | n+1, j => roll n (dec j true)

@[simp] theorem stay (j : IndexAt m) : dec j false = j := rfl

theorem roll_add (a b : Nat) (j : IndexAt m) :
    roll (a+b) j = roll b (roll a j) := by
  induction a generalizing j
  · simp [roll]
  rename_i a ih
  rw [Nat.succ_add, roll, ih, roll]

theorem roll_le (j : IndexAt m) (h : n ≤ j.val) :
    (roll n j).val = j.val - n := by
  induction n generalizing j
  · rfl
  rename_i n ih
  have dec_val : (dec j true).val = j.val - 1 := by
    simp [dec, idx, down, show j.val ≠ 0 by omega]
  rw [roll, ih _ (by omega), dec_val]
  omega

theorem roll_to (j : IndexAt m) : roll (j.val+1) j = top m := by
  rw [roll_add]
  apply Fin.ext
  have hit : (roll j.val j).val = 0 := by rw [roll_le _ (Nat.le_refl _), Nat.sub_self]
  simp [roll, dec, idx, down, hit, top]

theorem roll_id (j : IndexAt m) : roll (m+1) j = j := by
  rw [show m+1 = (j.val+1) + (m-j.val) by omega, roll_add, roll_to]
  apply Fin.ext
  rw [roll_le _ (by simp [top])]
  simp [top, Nat.sub_sub_self (Nat.le_of_lt_succ j.isLt)]

def turn (a b : Nat) (p : Place m) : Place m :=
  (p.1, roll (if p.1 then b else a) p.2)

theorem roll_step (n : Nat) (j : IndexAt m) :
    roll (n-1) (dec j (decide (0 < n))) = roll n j := by
  cases n <;> rfl

theorem turns_at_once (m a b : Nat) (ha : a ≤ n) (hb : b ≤ n) :
    Generated m n (turn a b) := by
  induction n generalizing a b
  · have : a = 0 ∧ b = 0 := by omega
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨[], Nat.le_refl _, by simp [turn, roll]⟩
  rename_i n ih
  obtain ⟨w, hw, eq⟩ := ih (a-1) (b-1) (by omega) (by omega)
  refine ⟨.shift (decide (0 < a)) (decide (0 < b)) :: w, Nat.succ_le_succ hw, ?_⟩
  rintro ⟨side, j⟩
  cases side <;> simp only [List.foldl_cons, eq, turn, move, Bool.false_eq_true,
    if_false, if_true, roll_step]

def toTop (j : IndexAt m) := if j.val = m then 0 else j.val+1
def back (j : IndexAt m) := m-j.val

theorem toTop_le (j : IndexAt m) : toTop j ≤ m := by
  grind [toTop, Fin.isLt]

theorem arrive (j : IndexAt m) : roll (toTop j) j = top m := by
  unfold toTop
  split
  · exact Fin.ext (by assumption)
  exact roll_to j

theorem round_trip (i j : IndexAt m) :
    roll (back i) (roll (toTop i) j) = j := by
  rw [← roll_add]
  unfold back toTop
  split
  · simp_all [roll]
  rw [show i.val + 1 + (m-i.val) = m+1 by omega, roll_id]

theorem both_ways (i j : IndexAt m) :
    Function.LeftInverse (turn (back i) (back j) : Place m → Place m)
      (turn (toTop i) (toTop j)) := by
  rintro ⟨side, k⟩
  cases side <;> simp [turn, round_trip]

def ltop (m : Nat) : Place m := (false, top m)
def rtop (m : Nat) : Place m := (true, top m)

theorem at_top (x : IndexAt m) : x = top m ↔ x.val = m := Fin.ext_iff

theorem swap_top (m : Nat) :
    Generated m 1 (exchange (ltop m) (rtop m)) := by
  refine ⟨[.swap], Nat.le_refl _, ?_⟩
  rintro ⟨b, i⟩
  cases b <;> simp [move, exchange, ltop, rtop, at_top]
  all_goals by_cases h : i.val = m
  all_goals simp [h, at_top]

theorem merge_top (m : Nat) :
    Generated m 2 (collapse (rtop m) (ltop m)) := by
  refine ⟨[.merge, .shift false true], Nat.le_refl _, ?_⟩
  rintro ⟨b, i⟩
  cases b <;> simp [move, collapse, ltop, rtop, at_top]
  by_cases h : i.val = m <;> simp [h, dec, idx, down]

theorem merge_back (m : Nat) :
    Generated m 3 (collapse (ltop m) (rtop m)) := by
  have eq : collapse (ltop m) (rtop m) =
      exchange (ltop m) (rtop m) ∘ collapse (rtop m) (ltop m) := by
    grind [collapse, exchange]
  rw [eq]
  exact (closed m).join (merge_top m) (swap_top m)

theorem pair (i j : IndexAt m) :
    Generated m (2*m+1) (exchange (false,i) (true,j)) ∧
    Generated m (2*m+3) (collapse (false,i) (true,j)) ∧
    Generated m (2*m+3) (collapse (true,j) (false,i)) := by
  have go := turns_at_once m _ _ (toTop_le i) (toTop_le j)
  have ret := turns_at_once m (back i) (back j) (Nat.sub_le _ _) (Nat.sub_le _ _)
  have undo := both_ways i j
  have x : turn (toTop i) (toTop j) (false, i) = ltop m := by simp [turn, arrive, ltop]
  have y : turn (toTop i) (toTop j) (true, j) = rtop m := by simp [turn, arrive, rtop]
  exact ⟨(closed m).pad ((closed m).exchangeAt go ret undo x y (swap_top m)) (by omega),
    (closed m).pad ((closed m).collapseAt go ret undo x y (merge_back m)) (by omega),
    (closed m).pad ((closed m).collapseAt go ret undo y x (merge_top m)) (by omega)⟩

theorem cross (x y : Place m) (d : x.1 ≠ y.1) :
    Generated m (2*m+1) (exchange x y) ∧ Generated m (2*m+3) (collapse x y) := by
  obtain ⟨b, i⟩ := x
  obtain ⟨c, j⟩ := y
  cases b <;> cases c <;> simp at d
  · exact ⟨(pair i j).1, (pair i j).2.1⟩
  rw [exchange_comm]
  exact ⟨(pair j i).1, (pair j i).2.2⟩

def domain (m : Nat) : List (Place m) :=
  (List.finRange (m+1)).map (false, ·) ++ (List.finRange (m+1)).map (true, ·)

theorem covered (p : Place m) : p ∈ domain m := by
  cases p with | mk b i => cases b <;> simp [domain]

def limit (m : Nat) := (6*m+5) * (2*m+2)

theorem compiler (f : Place m → Place m) : Generated m (limit m) f := by
  have flip : ∀ p : Place m, ∃ q : Place m, p.1 ≠ q.1 := fun p =>
    ⟨(!p.1, p.2), by simp⟩
  have built := (closed m).full (domain m) covered Prod.fst flip
    (fun x y h => (cross x y h).1) (fun x y h => (cross x y h).2) (by omega) f
  have sz : (domain m).length = 2*m+2 := by
    simp [domain]; omega
  rw [sz, show 2*m+1 + (2*m+3) + (2*m+1) = 6*m+5 by omega] at built
  exact built

/-- Keep just the final scan when intermediate results are unnecessary. -/
def compact (m : Nat) (ops : List Command) :=
  ops.flatMap (code m) ++ Cycle.on (width m)

theorem bare (h : 0 < m) (p : Place m) (ops : List Command) :
    drive m (point p) (ops.flatMap (code m)) = point (ops.foldl move p) := by
  induction ops generalizing p
  · rfl
  rename_i op ops ih
  rw [List.flatMap_cons, join, correct h, ih, List.foldl_cons]

theorem bare_size (m : Nat) (ops : List Command) :
    (ops.flatMap (code m)).length = (5*width m-2)*ops.length := by
  induction ops
  · simp
  rename_i op ops ih
  rw [List.flatMap_cons, List.length_append, size, ih, List.length_cons, Nat.mul_succ,
    Nat.add_comm]

def monitoredBudget (m : Nat) := width m + (6*width m-2)*limit m
def finalBudget (m : Nat) := width m + ((5*width m-2)*limit m + width m)

/-- One list works from every possible input phase. Include the
startup cost once, even when just bounding a single transformation. -/
theorem universal (h : 0 < m) (f : Place m → Place m) :
    ∃ ops : List Command,
      (∀ p, drive m (point p) (ops.flatMap (frame m)) = point (f p)) ∧
      (∀ p, drive m (point p) (compact m ops) = point (f p)) ∧
      (true :: program m ops).length ≤ monitoredBudget m ∧
      width m + (compact m ops).length ≤ finalBudget m := by
  obtain ⟨ops, bound, eq⟩ := compiler f
  refine ⟨ops, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [compute h, eq]
  · intro p
    rw [compact, join, bare h, ← high, lap, eq]
  · rw [tx_length]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _
  rw [compact, List.length_append, bare_size, Cycle.on, List.length_replicate]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _) _

theorem fourteen : monitoredBudget 6 = 50527 := rfl

theorem sixteen : finalBudget 7 = 62450 := rfl

theorem sixty_six :
    width 32 + (6*width 32-2)*163 ≤ 65535 ∧
    65535 < width 32 + (6*width 32-2)*164 := by decide

end Pinwheel.Collective.Feedback.Ring
