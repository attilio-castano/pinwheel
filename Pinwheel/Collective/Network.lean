import Pinwheel.Collective.Wires

/-! A transaction of four Ready machines. At the cut the reader has
asserted GO. Both sources are preloaded and all four waits are armed
in time for the corresponding input to leave the synchronizers. -/
namespace Pinwheel.Collective.Comparison

open Program.StreamingReady
open Pipeline

variable {a : Nat} {lt eq : Bool} {xs ys : List Bool}
variable {l r : Sender a lt eq} {x : Latch a} {y : Reader a}
variable {c d t : Nat} {wave : Wave}

structure Wired (l r : Sender a lt eq) (x : Latch a) (y : Reader a) : Prop where
  left : (l.input 0).rawInputs[0] = (!(y.state 0).pins.enabled[0])
  right : (r.input 0).rawInputs[0] = (!(y.state 0).pins.enabled[0])
  latch : ∀ j, inputs x j = nets (l.state j).pins (r.state j).pins (x.state j).pins
  reader : ∀ j, inputs y j = inputs x j

def NoRestart (x : Latch a) (untilEdge : Nat) : Prop :=
  ∀ t, t < untilEdge → (x.input t).command ≠ 3

private def Before (x : Latch a) (j : Nat) : Prop :=
  Watching (x.state (j + 2)) ∧ ∀ k, k ≤ j + 2 → (x.state k).pins = sink 0

private theorem clear (wired : Wired l r x y) (emit : Unclamped l r wave)
    (still : (x.state t).pins = sink 0) (within : t < wave.length) :
    inputs x t = raw wave t := by
  rw [wired.latch, nets, still, (emit t within).2.2]
  simp [sink]

private theorem initial (armed : LatchArmed x) : Before x 0 := by
  refine ⟨armed.2, fun k h => ?_⟩
  rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl
  · exact armed.1.1
  · exact armed.1.2.1
  · exact armed.2.2.2.2.2

private theorem untilMatch (wired : Wired l r x y) (emit : Unclamped l r wave)
    (armed : LatchArmed x) (first : First (raw wave) (true, false) c)
    (within : c < wave.length) (le : t ≤ c) : Before x t := by
  induction t
  · exact initial armed
  rename_i t ih
  have pre := ih (by omega)
  have miss : inputs x t ≠ (true, false) := by
    rw [clear wired emit (pre.2 t (by omega)) (by omega)]
    exact fun equal => Nat.not_lt_of_ge (first.2 t equal) le
  have next := watch pre.1 miss
  refine ⟨next, fun k h => ?_⟩
  by_cases earlier : k ≤ t + 2
  · exact pre.2 k earlier
  rw [show k = t + 3 by omega]
  exact next.2.2.2.2

private theorem heldLow {m : Nat} (start : Latched (x.state c)) (keep : NoRestart x m)
    (fromC : c ≤ t) (toM : t ≤ m) : Latched (x.state t) := by
  induction fromC
  · exact start
  rename_i j _ ih
  exact retain (ih (by omega)) (keep j toM)

/-- The prediction uses only the two unmodified source histories.
Even though X feeds back to the latch itself, there is no earlier firing. -/
theorem latchTrace {m : Nat} (wired : Wired l r x y) (emit : Unclamped l r wave)
    (armed : LatchArmed x) (first : First (raw wave) (true, false) c)
    (within : c < wave.length) (keep : NoRestart x m) :
    (x.state (c + 5)).phase = .completed ∧
    ∀ t, t ≤ m → (x.state t).pins = if t < c + 5 then sink 0 else sink 1 := by
  have pre := untilMatch wired emit armed first within (Nat.le_refl c)
  have seen := clear wired emit (pre.2 c (by omega)) within
  obtain ⟨next, last, active, stop⟩ := pull pre.1 (seen.trans first.1)
  refine ⟨stop, fun t h => ?_⟩
  split
  · rcases show t ≤ c + 2 ∨ t = c + 3 ∨ t = c + 4 by omega with early | rfl | rfl
    · exact pre.2 _ early
    · exact next
    · exact last
  exact (heldLow (c := c + 5) ⟨active, Or.inl stop⟩ keep (by omega) h).1

private theorem readerWave {m : Nat} (wired : Wired l r x y) (emit : Unclamped l r wave)
    (flagAt : ∀ j, j ≤ m → (x.state j).pins = if j < c + 5 then sink 0 else sink 1)
    (h : t ≤ m) (bound : t < wave.length) :
    inputs y t = clamped wave c t := by
  rw [wired.reader, wired.latch, flagAt _ h, nets, (emit t bound).2.2]
  by_cases early : t < c + 5
  all_goals simp [clamped, early, sink]

private theorem untilRequest (armed : ReaderArmed y)
    (signal : ∀ i, i ≤ d + 3 → inputs y i = clamped wave c i)
    (first : First (clamped wave c) (false, true) d) (h : t ≤ d) :
    Listening (y.state (t + 2)) := by
  induction t
  · exact armed.2
  rename_i t ih
  refine listen (ih (by omega)) ?_
  rw [signal t (by omega)]
  exact fun equal => Nat.not_lt_of_ge (first.2 t equal) h

structure Ready (l r : Sender a lt eq) (x : Latch a) (y : Reader a)
    (xs ys : List Bool) : Prop where
  left : SourceArmed l 0 xs
  right : SourceArmed r 0 ys
  flag : LatchArmed x
  gate : ReaderArmed y
  hold : NoRestart x (4 * xs.length + 8)

def Finished (l r : Sender a lt eq) (x : Latch a) (y : Reader a)
    (xs ys : List Bool) (c d : Nat) : Prop :=
  c ≤ 4 * xs.length + 14 ∧ d ≤ 4 * xs.length + 5 ∧
  (l.state (4 * xs.length + 20)).phase = .completed ∧
  (r.state (4 * xs.length + 20)).phase = .completed ∧
  (x.state (c + 5)).phase = .completed ∧
  Records y d (compareBits lt eq xs ys)

/-- From the GO edge to a one-bit FIFO entry and all four completions.
No detector response time, transmitted wave or captured value is assumed. -/
theorem network (size : xs.length = ys.length) (nonempty : xs ≠ [])
    (wired : Wired l r x y) (ready : Ready l r x y xs ys) :
    ∃ c d, Responds (message lt eq xs ys) c d ∧ Finished l r x y xs ys c d := by
  have other : ys ≠ [] := fun empty => nonempty (List.length_eq_zero_iff.mp (by simp [size, empty]))
  have go : (!(y.state 0).pins.enabled[0]) = false := by simp [ready.gate.1, sink]
  obtain ⟨aSent, aDone⟩ := sends ready.left nonempty (wired.left.trans go)
  obtain ⟨bSent, bDone⟩ := sends ready.right other (wired.right.trans go)
  have emit := unforced size aSent bSent
  obtain ⟨c, d, run⟩ : ∃ c d, Responds (message lt eq xs ys) c d := live _ eq
  obtain ⟨tc, td, len⟩ := bounds size run
  obtain ⟨stop, pins⟩ :=
    latchTrace wired emit ready.flag (latch_time.mp run.1) (by omega) ready.hold
  have seen : ∀ i, i ≤ d + 3 → inputs y i = clamped (message lt eq xs ys) c i :=
    fun i hi => readerWave wired emit pins (by omega) (by omega)
  have waiting := untilRequest ready.gate seen run.2 (Nat.le_refl d)
  have result := record waiting ((seen d (by omega)).trans run.2.1)
  rw [seen _ (by omega)] at result
  simp only [Nat.zero_add, ← size] at aDone bDone
  refine ⟨c, d, run, tc, td, aDone, bDone, stop, ?_⟩
  rw [← comparison lt eq xs ys size run]
  exact result

end Pinwheel.Collective.Comparison
