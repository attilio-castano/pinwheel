import Std

/-! First differences on two open-drain lines. Time is measured in
pre-edge raw samples from launch. The hypotheses are the waveforms and
latencies of the four-clock variant, separately tested at the pins. -/
namespace Pinwheel.Collective.Comparison

abbrev Pair := Bool × Bool
abbrev Wave := List Pair

def raw (wave : Wave) (i : Nat) : Pair := wave[i]?.getD (false, false)

/-- If the first detector fires at c, its idle driver pulls X low five
clocks later. It sees this very same wire while waiting for its input. -/
def clamped (wave : Wave) (c i : Nat) : Pair :=
  (decide (i < c + 5) && (raw wave i).1, (raw wave i).2)

def First (signal : Nat → Pair) (p : Pair) (t : Nat) : Prop :=
  signal t = p ∧ ∀ i, signal i = p → t ≤ i

def Responds (wave : Wave) (c d : Nat) : Prop :=
  First (clamped wave c) (true, false) c ∧ First (clamped wave c) (false, true) d

def verdict (wave : Wave) (c d : Nat) := (clamped wave c (d + 3)).1

def block (lt : Bool) (p : Pair) : Wave := [p, p, p, (lt, lt)]

def ending (eq : Bool) : Wave :=
  [(false, true), (false, true)] ++ List.replicate 6 (eq, true) ++
  [(false, true)] ++ List.replicate 6 (true, false) ++ [(false, false)]

def message (lt eq : Bool) (xs ys : List Bool) : Wave :=
  List.replicate 4 (false, false) ++ [(lt, lt)] ++
  (xs.zip ys).flatMap (block lt) ++ ending eq

def compareBits (lt eq : Bool) (xs ys : List Bool) : Bool :=
  (lt && decide (xs < ys)) || (eq && decide (xs = ys))

/-- Only a short neighborhood of the first unequal pair matters. -/
def Distinguishes (wave : Wave) (answer : Bool) : Prop :=
  ∃ i, (∀ j, j < i → (raw wave j).1 = (raw wave j).2) ∧
    (raw wave i).1 ≠ (raw wave i).2 ∧
    ((raw wave i).1 = true → (raw wave (i + 1)).2 = false) ∧
    (!(raw wave i).1 && (raw wave (i + 3)).1) = answer

variable {wave : Wave} {c d : Nat} {answer : Bool}

private theorem prepend (a : Bool) (h : Distinguishes wave answer) :
    Distinguishes ((a, a) :: wave) answer := by
  obtain ⟨i, same, diff, hold, sample⟩ := h
  refine ⟨i + 1, ?_, diff, hold, sample⟩
  intro j lt
  cases j
  · rfl
  · exact same _ (Nat.lt_of_succ_lt_succ lt)

private theorem body (lt eq : Bool) (xs ys : List Bool) (size : xs.length = ys.length) :
    Distinguishes ((xs.zip ys).flatMap (block lt) ++ ending eq) (compareBits lt eq xs ys) := by
  induction xs generalizing ys
  all_goals cases ys
  all_goals simp [compareBits, List.cons_lt_cons_iff] at *
  · refine ⟨0, fun i h => False.elim (Nat.not_lt_zero i h), ?_, ?_, ?_⟩
    all_goals simp [raw, ending, List.replicate_succ]
  rename_i a xs ih b ys
  specialize ih ys size
  cases a
  all_goals cases b
  all_goals simp
  · exact prepend false (prepend false (prepend false (prepend lt ih)))
  · refine ⟨0, fun i h => False.elim (Nat.not_lt_zero i h), ?_, ?_, ?_⟩
    all_goals simp [raw, block, show false < true by decide]
  · refine ⟨0, fun i h => False.elim (Nat.not_lt_zero i h), ?_, ?_, ?_⟩
    all_goals simp [raw, block, show ¬ true < false by decide]
  · exact prepend true (prepend true (prepend true (prepend lt ih)))

private theorem unchanged {i : Nat} (h : i < c + 5) : clamped wave c i = raw wave i := by
  simp [clamped, h]

theorem first_difference (h : Distinguishes wave answer) (run : Responds wave c d) :
    verdict wave c d = answer := by
  obtain ⟨i, agree, diff, hold, sample⟩ := h
  obtain ⟨⟨latch, earlyC⟩, ⟨reader, earlyD⟩⟩ := run
  rw [unchanged (by omega)] at latch
  have ic : i ≤ c := by
    apply Nat.le_of_not_lt
    intro e
    have bad := agree c e
    simp [latch] at bad
  have id : i ≤ d := by
    apply Nat.le_of_not_lt
    intro e
    have bad := agree d e
    rw [unchanged (by omega)] at reader
    simp [reader] at bad
  cases x : (raw wave i).1
  · simp [x] at diff
    have pair : raw wave i = (false, true) := Prod.ext x diff
    have di := earlyD i ((unchanged (by omega)).trans pair)
    rw [verdict, Nat.le_antisymm di id, unchanged (by omega)]
    simpa [x] using sample
  · simp [x] at diff
    have pair : raw wave i = (true, false) := Prod.ext x diff
    have ci := earlyC i ((unchanged (by omega)).trans pair)
    have one : (raw wave d).2 = true := congrArg Prod.snd reader
    have d₀ : d ≠ i := fun h => by simp [h, diff] at one
    have d₁ : d ≠ i + 1 := fun h => by simp [h, hold x] at one
    have late : ¬d + 3 < c + 5 := by omega
    simpa [verdict, clamped, late, x] using sample

/-- Four clocks per bit, with independently selectable outcomes for a
smaller input and a tie. The larger-input outcome is forced low. -/
theorem comparison (lt eq : Bool) (xs ys : List Bool) (size : xs.length = ys.length)
    (run : Responds (message lt eq xs ys) c d) :
    verdict (message lt eq xs ys) c d = compareBits lt eq xs ys := by
  refine first_difference ?_ run
  exact prepend false (prepend false (prepend false (prepend false (prepend lt (body lt eq xs ys size)))))

private theorem earliest {f : Nat → Pair} {p : Pair} {i : Nat} (hit : f i = p) :
    ∃ t, First f p t := by
  induction i using Nat.strongRecOn
  rename_i i ih
  by_cases prior : ∃ j, j < i ∧ f j = p
  · obtain ⟨j, lt, seen⟩ := prior
    exact ih j lt seen
  exact ⟨i, hit, fun j matchAt => Nat.le_of_not_lt (fun lt => prior ⟨j, lt, matchAt⟩)⟩

theorem latch_time : First (clamped wave c) (true, false) c ↔ First (raw wave) (true, false) c := by
  constructor
  · rintro ⟨hit, first⟩
    rw [unchanged (by omega)] at hit
    refine ⟨hit, fun i e => ?_⟩
    by_cases h : c ≤ i
    · exact h
    · exact first i ((unchanged (by omega)).trans e)
  · rintro ⟨hit, first⟩
    refine ⟨(unchanged (by omega)).trans hit, fun i e => ?_⟩
    by_cases h : c ≤ i
    · exact h
    · rw [unchanged (by omega)] at e
      exact first _ e

/-- Even without a data mismatch, both detector events exist. -/
theorem live (xs : Wave) (eq : Bool) : ∃ c d, Responds (xs ++ ending eq) c d := by
  have h : raw (xs ++ ending eq) (xs.length + 9) = (true, false) := by
    rw [raw, List.getElem?_append_right (by omega)]
    simp [ending]
  obtain ⟨c, first⟩ := earliest h
  have request : clamped (xs ++ ending eq) c xs.length = (false, true) := by
    simp [clamped, raw, ending]
  obtain ⟨d, second⟩ := earliest request
  exact ⟨c, d, latch_time.mpr first, second⟩

theorem unique {j k : Nat} (x : Responds wave c d) (y : Responds wave j k) : c = j ∧ d = k := by
  have a := latch_time.mp x.1
  have b := latch_time.mp y.1
  have eq := Nat.le_antisymm (a.2 _ b.1) (b.2 _ a.1)
  subst j
  exact ⟨rfl, Nat.le_antisymm (x.2.2 _ y.2.1) (y.2.2 _ x.2.1)⟩

theorem comparisons (xs ys : List Bool) (size : xs.length = ys.length) :
    (∀ c d, Responds (message false true xs ys) c d →
      (verdict (message false true xs ys) c d = true ↔ xs = ys)) ∧
    (∀ c d, Responds (message true false xs ys) c d →
      (verdict (message true false xs ys) c d = true ↔ xs < ys)) ∧
    (∀ c d, Responds (message true true xs ys) c d →
      (verdict (message true true xs ys) c d = true ↔ xs ≤ ys)) := by
  refine ⟨fun i j h => ?_, fun i j h => ?_, fun i j h => ?_⟩
  all_goals rw [comparison _ _ xs ys size h]
  all_goals simp [compareBits]
  letI : Std.Irrefl (α := Bool) (· < ·) := ⟨by decide⟩
  letI : Std.Trichotomous (α := Bool) (· < ·) := ⟨by decide⟩
  letI : Std.Asymm (α := Bool) (· < ·) := ⟨by decide⟩
  exact List.le_iff_lt_or_eq.symm

/-- Fixed-width private payloads and otherwise deterministic behavior.
The decoder may simulate the entire network, including feedback, and is
given the opponent's input for free. One mixed entry differing from the
common diagonal suffices for every pair of different values. -/
theorem payload_bound {n k : Nat} (send : Fin n → Fin (2^k))
    (receive : Fin (2^k) → Fin n → Bool) (tie : Bool)
    (diag : ∀ i, receive (send i) i = tie)
    (mixed : ∀ i j, i ≠ j → receive (send i) j ≠ tie ∨ receive (send j) i ≠ tie) :
    n ≤ 2^k := by
  have nd : ((List.finRange n).map send).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp (fun {i j} ne eq => ?_) (List.nodup_finRange n)
    rcases mixed i j ne with ij | ji
    · exact ij (by simpa only [eq] using diag j)
    · exact ji (by simpa only [← eq] using diag i)
  have h := nd.length_le_of_subset (l₂ := List.finRange (2^k)) (fun x _ => List.mem_finRange x)
  simpa using h

end Pinwheel.Collective.Comparison
