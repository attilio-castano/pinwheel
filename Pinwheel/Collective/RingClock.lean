import Pinwheel.Collective.RingRead

/-! Connect word-level state updates to the outputs of two Ready
histories. The raw X waveform and the launch configuration are
explicit hypotheses. -/
namespace Pinwheel.Collective.Feedback.Ring

open Cycle PairClock Program.StreamingReady Pipeline

variable {m t a : Nat} {p d : Program} {h : Pair a p d} {hi : Fin 256}

theorem samples_append (s : Joint) (x y : List Bool) :
    samples (period m) s (x ++ y) =
      samples (period m) s x ++ samples (period m) (drive m s x) y := by
  induction x generalizing s
  · rfl
  rename_i b bs ih
  exact congrArg (s.u :: ·) (ih (symbol (period m) s b))

@[simp] theorem samples_length (r : Nat) (s : Joint) (w : List Bool) :
    (samples r s w).length = w.length := by
  induction w generalizing s
  · rfl
  rename_i b bs ih
  simp [samples, ih]

theorem slice (s : Joint) (x y : List Bool) :
    ((samples (period m) s (x ++ on (width m) ++ y)).drop x.length).take (width m) =
      samples (period m) (drive m s x) (on (width m)) := by
  rw [List.append_assoc, samples_append, List.drop_left' (by simp),
    samples_append, List.take_left' (by simp [on])]

def offset (m n : Nat) := 2*m+2 + (6*width m-2)*n + (5*width m-2)

def window (m : Nat) (rx : List Bool) (i : Nat) :=
  (rx.drop (offset m i)).take (width m)

theorem monitor (bound : 0 < m) (before rest : List Command) (op : Command) :
    window m (samples (period m) first (program m (before ++ op :: rest))) before.length =
      observe (move (before.foldl move (start m)) op) := by
  have eq : program m (before ++ op :: rest) =
      program m before ++ code m op ++ on (width m) ++ rest.flatMap (frame m) := by
    simp [program, List.flatMap_append, frame, List.append_assoc]
  have sz : offset m before.length = (program m before ++ code m op).length := by
    simp only [program, offset, clocks, size, on, List.length_append, List.length_replicate]
  rw [eq, window, sz, slice, join, run bound, correct bound]
  rfl

theorem stride_eq (span : hi.val+1 = 8*m) : (vary hi).stride = period m := by
  simp [Profile.stride, vary, e, period]
  omega

theorem guarded (span : hi.val+1 = 8*m) (w : List Bool)
    (lhs : Armed c h.left t (4*w.length))
    (rhs : Armed (vary hi) h.right t (4*w.length))
    (go : Wired h t true) (wire : Symbols h (t+4) w) :
    Live h hi (t+4+4*w.length) (drive m first w) 0 ∧
      read h (t+4) w.length = samples (period m) first w := by
  have eq := stride_eq span
  have result := stream (PairClock.start lhs rhs go) wire
  rw [eq] at result
  exact result

theorem monitored (span : hi.val+1 = 8*m) (before rest : List Command) (op : Command)
    (w : List Bool) (codeword : w = program m (before ++ op :: rest))
    (lhs : Armed c h.left t (4*w.length))
    (rhs : Armed (vary hi) h.right t (4*w.length))
    (go : Wired h t true) (wire : Symbols h (t+4) w) (q : Place m) :
    window m (read h (t+4) w.length) before.length = observe q ↔
      move (before.foldl move (start m)) op = q := by
  rw [(guarded span w lhs rhs go wire).2, codeword, monitor (by omega)]
  exact ⟨fun eq => recover eq, congrArg observe⟩

theorem final_scan (s : Joint) (xs : List Bool) :
    (samples (period m) s (xs ++ on (width m))).drop xs.length =
      samples (period m) (drive m s xs) (on (width m)) := by
  rw [samples_append, List.drop_left' (by simp)]

/-- Once at a represented phase, one waveform implements the
function for every initial phase. At the end the phase and the
last full scan agree on the new value. -/
def Realizes (hi : Fin 256) (w : List Bool) (f : Place m → Place m) :=
  width m ≤ w.length ∧
  ∀ {a t p d k} (h : Pair a p d) (q : Place m),
    Live h hi t (point q) (k+4*w.length) → Symbols h t w →
    Live h hi (t+4*w.length) (point (f q)) k ∧
      (read h t w.length).drop (w.length - width m) = observe (f q)

theorem compile (span : hi.val+1 = 8*m) (f : Place m → Place m) :
    ∃ w, width m + w.length ≤ finalBudget m ∧ Realizes hi w f := by
  obtain ⟨ops, bound, ok⟩ := compiler f
  refine ⟨compact m ops, ?_, ?_⟩
  · rw [compact, List.length_append, bare_size, on, List.length_replicate]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _) _
  refine ⟨by rw [compact, List.length_append, on, List.length_replicate]; omega, ?_⟩
  intro a t p d k h q live wire
  have eq := stride_eq span
  have both := streamReserved live wire
  rw [eq, ← drive, compact, join, bare (by omega), ← high, lap, ok] at both
  refine ⟨both.1, ?_⟩
  rw [compact, both.2]
  have sz : ∀ xs : List Bool, (xs ++ on (width m)).length - width m = xs.length := by
    intro xs; simp [on]
  rw [sz, final_scan, bare (by omega), ok]
  rfl

/-- Concatenation adds the time budgets and composes the
transformations. The first scan does not need to be consumed
before execution of the second word. -/
theorem Realizes.seq {x y : List Bool} {f g : Place m → Place m}
    (a : Realizes hi x f) (b : Realizes hi y g) :
    Realizes hi (x ++ y) (g ∘ f) := by
  refine ⟨by rw [List.length_append]; have := b.1; omega, ?_⟩
  intro len t p d k h q live wire
  rw [symbols_append] at wire
  rw [List.length_append, Nat.mul_add,
    show k+(4*x.length+4*y.length) = (k+4*y.length)+4*x.length by omega] at live
  have mid := (a.2 h q live wire.1).1
  obtain ⟨endPhase, endRead⟩ := b.2 h (f q) mid wire.2
  rw [List.length_append, Nat.mul_add, ← Nat.add_assoc, Function.comp_apply]
  refine ⟨endPhase, ?_⟩
  rw [read_append, show x.length + y.length - width m = x.length + (y.length - width m) by
    have := b.1; omega, ← List.drop_drop, List.drop_left' (by simp), endRead]

def primeWord (m : Nat) (w : List Bool) := on (2*m+2) ++ w

theorem primed_size (m : Nat) (w : List Bool) :
    (true :: primeWord m w).length = width m + w.length := by
  simp [primeWord, on, width]
  omega

theorem Realizes.launch {w : List Bool} {f : Place m → Place m}
    (prog : Realizes hi w f) (span : hi.val+1 = 8*m)
    (lhs : Armed c h.left t (4*(primeWord m w).length))
    (rhs : Armed (vary hi) h.right t (4*(primeWord m w).length))
    (go : Wired h t true) (wire : Symbols h (t+4) (primeWord m w)) :
    Live h hi (t+4+4*(primeWord m w).length) (point (f (start m))) 0 ∧
      (read h (t+4) (primeWord m w).length).drop ((primeWord m w).length - width m) =
        observe (f (start m)) := by
  have ok := PairClock.start lhs rhs go
  have eq := stride_eq span
  rw [primeWord, List.length_append, Nat.mul_add, Nat.add_comm _ (4*w.length)] at ok
  rw [primeWord, symbols_append] at wire
  have pre := (streamReserved ok wire.1).1
  rw [eq, ← drive, ← high, seed] at pre
  obtain ⟨live, out⟩ := prog.2 (k := 0) h (start m) (by rw [Nat.zero_add]; exact pre) wire.2
  rw [primeWord, List.length_append, Nat.mul_add, ← Nat.add_assoc]
  refine ⟨live, ?_⟩
  rw [read_append, show (on (2*m+2)).length + w.length - width m =
      (on (2*m+2)).length + (w.length - width m) by have := prog.1; omega,
    ← List.drop_drop, List.drop_left' (by simp), out]

theorem fit (f : Place 7 → Place 7) :
    ∃ w, (true :: primeWord 7 w).length ≤ 62450 ∧ Realizes 55 w f := by
  obtain ⟨w, bound, pr⟩ := compile (hi := 55) (by decide) f
  rw [sixteen] at bound
  exact ⟨w, by rw [primed_size]; exact bound, pr⟩

end Pinwheel.Collective.Feedback.Ring
