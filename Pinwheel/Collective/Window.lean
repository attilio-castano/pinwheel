import Pinwheel.Collective.Comparison

/-! Exactly which integer clamp delays classify all raw input pairs?
The three-clock model offers one pair, then 00, then 11. Both reader
samples come from the same pin, four clocks apart. -/
namespace Pinwheel.Collective.Order
open Comparison

def cell (p : Pair) : Wave := [p, (false, false), (true, true)]

def pulse : Wave :=
  [(false, true), (false, true), (true, false), (true, false),
    (true, false), (true, false), (false, true)]

def body (xs ys : List Bool) : Wave := (xs.zip ys).flatMap cell ++ pulse

def start : Wave := List.replicate 4 (false, false) ++ [(true, true)]

def line (delay : Nat) (w : Wave) (c j : Nat) : Pair :=
  (decide (j < c + delay) && (raw w j).1, (raw w j).2)

def Matches (delay : Nat) (w : Wave) (c d : Nat) : Prop :=
  First (raw w) (true, false) c ∧ First (line delay w c) (false, true) d

def samples (delay : Nat) (w : Wave) (c d : Nat) : Pair :=
  ((line delay w c (d+4)).1, (line delay w c (d+8)).1)

def code (xs ys : List Bool) : Pair := (decide (xs = ys), decide (xs < ys))

def Correct (delay : Nat) (w : Wave) (answer : Pair) : Prop :=
  ∀ c d, Matches delay w c d → samples delay w c d = answer

variable {delay c d j : Nat} {w : Wave} {answer : Pair} {xs ys : List Bool}

theorem total (w : Wave) (delay : Nat) :
    ∃ c d, Matches delay (w ++ pulse) c d ∧ c ≤ w.length + 2 ∧ d ≤ w.length := by
  have flag : raw (w ++ pulse) (w.length + 2) = (true, false) := by
    rw [raw, List.getElem?_append_right (by omega)]
    simp [pulse]
  obtain ⟨c, x⟩ := earliest flag
  have read : line delay (w ++ pulse) c w.length = (false, true) := by
    simp [line, raw, pulse]
  obtain ⟨d, y⟩ := earliest read
  exact ⟨c, d, ⟨x, y⟩, x.2 _ flag, y.2 _ read⟩

private theorem unchanged (early : j < c + delay) :
    line delay w c j = raw w j := by
  simp [line, early]

theorem feedback (positive : 0 < delay) :
    First (line delay w c) (true, false) c ↔ First (raw w) (true, false) c := by
  constructor
  · rintro ⟨hit, first⟩
    refine ⟨(unchanged (by omega)).symm.trans hit, fun i h => ?_⟩
    by_cases after : c ≤ i
    · exact after
    exact first i ((unchanged (by omega)).trans h)
  · rintro ⟨hit, first⟩
    refine ⟨(unchanged (by omega)).trans hit, fun i h => ?_⟩
    by_cases after : c ≤ i
    · exact after
    rw [unchanged (by omega)] at h
    exact first i h

private theorem shift (b : Bool) :
    line delay ((b,b) :: w) (c+1) (j+1) = line delay w c j := by
  simp [line, raw, Nat.succ_add]

private theorem prepend (b : Bool) (ok : Correct delay w answer) :
    Correct delay ((b,b) :: w) answer := by
  rintro c d ⟨⟨xc, first⟩, ⟨yd, second⟩⟩
  cases c
  · simp [raw] at xc
  rename_i c
  cases d
  · rw [unchanged (by omega)] at yd
    simp [raw] at yd
  rename_i d
  have x : First (raw w) (true, false) c :=
    ⟨xc, fun i h => Nat.le_of_succ_le_succ (first (i+1) h)⟩
  rw [shift] at yd
  have y : First (line delay w c) (false, true) d :=
    ⟨yd, fun i h => Nat.le_of_succ_le_succ (second (i+1) ((shift b).trans h))⟩
  rw [← ok c d ⟨x, y⟩, samples, Nat.succ_add, Nat.succ_add, shift, shift]
  rfl

private theorem lateLatch (first : First (raw (cell (false,true) ++ w)) (true,false) c) :
    3 ≤ c := by
  have hit := first.1
  apply Nat.le_of_not_lt
  intro early
  rcases show c = 0 ∨ c = 1 ∨ c = 2 by omega with rfl | rfl | rfl
  all_goals simp [raw, cell] at hit

private theorem lateRead (first : First (line delay (cell (true,false) ++ w) c) (false,true) d) :
    3 ≤ d ∨ c + delay ≤ d := by
  by_cases early : d < c + delay
  · left
    have hit := first.1
    rw [unchanged early] at hit
    apply Nat.le_of_not_lt
    intro before
    rcases show d = 0 ∨ d = 1 ∨ d = 2 by omega with rfl | rfl | rfl
    all_goals simp [raw, cell] at hit
  exact Or.inr (by omega)

private theorem smaller (slow : 6 ≤ delay) (ps : List Pair) :
    Correct delay (cell (false,true) ++ (ps.flatMap cell ++ pulse)) (false,true) := by
  rintro c d ⟨x, y⟩
  have later := lateLatch x
  have zero := y.2 0 ((unchanged (by omega)).trans rfl)
  rw [Nat.eq_zero_of_le_zero zero, samples, unchanged (by omega), unchanged (by omega)]
  cases ps
  · rfl
  rename_i p ps
  cases ps
  all_goals rfl

private theorem greater (fast : delay ≤ 7) (w : Wave) :
    Correct delay (cell (true,false) ++ w) (false,false) := by
  rintro c d ⟨x, y⟩
  have zero := x.2 0 rfl
  have later := lateRead y
  simp [samples, line, show ¬ d+4 < c+delay by omega, show ¬ d+8 < c+delay by omega]

private theorem tie (slow : 6 ≤ delay) : Correct delay pulse (true,false) := by
  rintro c d ⟨_, y⟩
  have zero := y.2 0 ((unchanged (by omega)).trans rfl)
  rw [Nat.eq_zero_of_le_zero zero]
  simp [samples, line, raw, pulse, show 4 < c + delay by omega]

theorem classify (slow : 6 ≤ delay) (fast : delay ≤ 7) (same : xs.length = ys.length) :
    Correct delay (body xs ys) (code xs ys) := by
  induction xs generalizing ys
  all_goals cases ys
  all_goals simp [code, List.cons_lt_cons_iff, body] at *
  · exact tie slow
  rename_i a xs ih b ys
  specialize ih same
  cases a
  all_goals cases b
  all_goals simp [show false < true by decide, show ¬ true < false by decide]
  · exact prepend false (prepend false (prepend true ih))
  · exact smaller slow _
  · exact greater fast _
  · exact prepend true (prepend false (prepend true ih))

private theorem skip (b : Bool) :
    Correct delay ((b,b) :: w) answer ↔ Correct delay w answer := by
  refine ⟨?_, prepend b⟩
  rintro ok c d ⟨x,y⟩
  have xm : First (raw ((b,b) :: w)) (true,false) (c+1) := by
    refine ⟨x.1, fun j h => ?_⟩
    cases j
    · simp [raw] at h
    exact Nat.succ_le_succ (x.2 _ h)
  have ym : First (line delay ((b,b) :: w) (c+1)) (false,true) (d+1) := by
    refine ⟨(shift b).trans y.1, fun j h => ?_⟩
    cases j
    · rw [unchanged (by omega)] at h
      simp [raw] at h
    rw [shift] at h
    exact Nat.succ_le_succ (y.2 _ h)
  have result := ok (c+1) (d+1) ⟨xm,ym⟩
  rw [samples, Nat.succ_add, Nat.succ_add, shift, shift] at result
  exact result

theorem launched : Correct delay (start ++ w) answer ↔ Correct delay w answer := by
  simp [start, List.replicate_succ, skip]

private theorem needsSix
    (ok : Correct delay (body [false,true] [true,false]) (false,true)) : 6 ≤ delay := by
  have seen : Matches delay (body [false,true] [true,false]) 3 0 := by
    refine ⟨⟨rfl, ?_⟩, (unchanged (by omega)).trans rfl, fun i _ => Nat.zero_le i⟩
    intro j h
    apply Nat.le_of_not_lt
    intro short
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
    all_goals simp [raw, body, cell] at h
  have result := congrArg Prod.snd (ok 3 0 seen)
  simp [samples, line] at result
  omega

private theorem atMostSeven (ok : Correct delay (body [true] [false]) (false,false)) :
    delay ≤ 7 := by
  apply Nat.le_of_not_lt
  intro slow
  have seen : Matches delay (body [true] [false]) 0 3 := by
    refine ⟨⟨rfl, fun i _ => Nat.zero_le i⟩, (unchanged (by omega)).trans rfl, ?_⟩
    intro j h
    apply Nat.le_of_not_lt
    intro short
    rw [unchanged (by omega)] at h
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
    all_goals simp [raw, body, cell] at h
  have result := congrArg Prod.fst (ok 0 3 seen)
  simp [samples, line, raw, body, cell, pulse, slow] at result

/-- The only universally correct integer delays, even with a fixed
64-bit preload bound. Necessity needs just two very short words. -/
theorem window :
    (∀ xs ys : List Bool, xs.length = ys.length → 1 ≤ xs.length → xs.length ≤ 64 →
      Correct delay (start ++ body xs ys) (code xs ys)) ↔ delay = 6 ∨ delay = 7 := by
  constructor
  · intro good
    have lower := launched.mp (good [false,true] [true,false] rfl (by decide) (by decide))
    have upper := launched.mp (good [true] [false] rfl (by decide) (by decide))
    have six := needsSix lower
    have seven := atMostSeven upper
    omega
  · exact fun time _ _ same _ _ => launched.mpr (classify (by omega) (by omega) same)

theorem result (time : delay = 6 ∨ delay = 7) (same : xs.length = ys.length) :
    let w := start ++ body xs ys
    ∃ c d, First (line delay w c) (true,false) c ∧ First (line delay w c) (false,true) d ∧
      c ≤ 5 + 3 * xs.length + 2 ∧ d ≤ 5 + 3 * xs.length ∧ samples delay w c d = code xs ys := by
  let data := start ++ (xs.zip ys).flatMap cell
  have width : data.length = 5 + 3 * xs.length := by
    simp only [data, start, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, List.length_flatMap, cell, List.map_const', List.sum_replicate_nat,
      List.length_zip, ← same, Nat.min_self]
    omega
  obtain ⟨c, d, run, h, k⟩ := total data delay
  rw [width] at h k
  have eq : start ++ body xs ys = data ++ pulse := List.append_assoc _ _ _ |>.symm
  rw [← eq] at run
  exact ⟨c, d, (feedback (by omega)).mpr run.1, run.2, h, k,
    launched.mpr (classify (by omega) (by omega) same) c d run⟩

end Pinwheel.Collective.Order
