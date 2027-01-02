import Pinwheel.Collective.Sender
import Pinwheel.Collective.Comparison

/-! The feedback detector and reader on the two-bit sampled input.
Times in the statements refer to pre-edge state and raw input. -/
namespace Pinwheel.Collective.Comparison

open Program.StreamingReady
open Pipeline

abbrev Latch (a : Nat) := Execution a latch.program
abbrev Reader (a : Nat) := Execution a detector.program

def inputs (h : Execution a p) (t : Nat) : Pair :=
  ((h.input t).rawInputs[0], (h.input t).rawInputs[1])

def Watching (s : State a) : Prop :=
  s.phase = .waiting ∧ s.pc = 0 ∧ s.current = flag ∧ s.remaining = 1 ∧ s.pins = sink 0

def LatchArmed (c : Latch a) : Prop :=
  Emits c 0 [sink 0, sink 0] ∧ Watching (c.state 2)

def Empty (s : State a) : Prop := s.rxUsed = 0 ∧ s.rxPartial = 0 ∧ s.rx.Contents []

def Listening (s : State a) : Prop :=
  s.phase = .waiting ∧ s.pc = 0 ∧ s.current = gate ∧ s.remaining = 1 ∧ Empty s

def ReaderArmed (d : Reader a) : Prop :=
  (d.state 0).pins = sink 1 ∧ Listening (d.state 2)

variable {a t : Nat} {c : Latch a} {d : Reader a}

private theorem matchX : ∀ b : BitVec 2, flag.guard.matches b =
    decide ((b[0], b[1]) = (true, false)) := by decide +kernel

private theorem matchY : ∀ b : BitVec 2, gate.guard.matches b =
    decide ((b[0], b[1]) = (false, true)) := by decide +kernel

private theorem seesX (w : Watching (c.state (t + 2))) :
    (c.state (t + 2)).waitReady = decide (inputs c t = (true, false)) := by
  rw [State.waitReady, w.2.2.1, sampling, matchX]
  rfl

theorem watch (w : Watching (c.state (t + 2))) (miss : inputs c t ≠ (true, false)) :
    Watching (c.state (t + 3)) := by
  have quiet := (seesX w).trans (decide_eq_false miss)
  obtain ⟨ph, pc, op, n, pins⟩ := w
  rw [ticking c (t := t + 2) (by simp [ph, Phase.busy])]
  simp [Watching, clock, engine, ph, pc, op, n, pins, quiet, flag, Instruction.guard, WaitLimit.expires]

private theorem detect (w : Watching (c.state (t + 2))) (hit : inputs c t = (true, false)) :
    (c.state (t + 3)).phase = .high ∧ (c.state (t + 3)).pc = 0 ∧
    (c.state (t + 3)).current = flag ∧ (c.state (t + 3)).remaining = 1 ∧
    (c.state (t + 3)).pins = sink 0 ∧ (c.state (t + 3)).countdown = 0 := by
  have ready := (seesX w).trans (decide_eq_true hit)
  obtain ⟨ph, pc, op, n, pins⟩ := w
  rw [ticking c (t := t + 2) (by simp [ph, Phase.busy])]
  simp [clock, engine, ph, pc, op, n, pins, ready, flag, Instruction.isStream,
    Instruction.cell, State.enterHigh, State.captureData]

theorem pull (w : Watching (c.state (t + 2))) (hit : inputs c t = (true, false)) :
    (c.state (t + 3)).pins = sink 0 ∧ (c.state (t + 4)).pins = sink 0 ∧
    (c.state (t + 5)).pins = sink 1 ∧ (c.state (t + 5)).phase = .completed := by
  obtain ⟨ph, pc, op, n, pins, zero⟩ := detect w hit
  have next : Fetch (c.state (t + 4)) 1 ∧ (c.state (t + 4)).pins = sink 0 := by
    rw [ticking c (t := t + 3) (by simp [ph, Phase.busy])]
    simp [Fetch, clock, engine, ph, pc, op, n, zero, flag, Instruction.isStream,
      Instruction.cell, Program.Streaming.Cell.basePins, sink]
  have row : latch.program.fetch 1 = some .halt := latch.program_fetch 1 (by simp [latchCode])
  exact ⟨pins, next.2, halts next.1 row⟩

def Latched (s : State a) : Prop := s.pins = sink 1 ∧ (s.phase = .completed ∨ s.phase = .free)

/-- A host release is harmless. Restarting the latch can change the answer. -/
theorem retain (on : Latched (c.state t)) (noStart : (c.input t).command ≠ 3) :
    Latched (c.state (t + 1)) := by
  obtain ⟨noInit, noReset⟩ := c.runtime t
  rw [c.transition, step]
  change (c.input t).command ≠ 15#4 at noReset
  change (c.input t).command ≠ 3#4 at noStart
  simp [noInit, noReset, noStart]
  split
  · exact ⟨rfl, Or.inr rfl⟩
  obtain ⟨pins, ph | ph⟩ := on
  all_goals simp [Latched, clock, engine, ph, pins]

theorem Empty.room {s : State a} (e : Empty s) : s.rx.writable = true := by
  simp [Program.Streaming.Queue.writable, ← e.2.2.length, Program.Streaming.queueDepth_positive]

theorem Empty.noPush {p : Program} {d : Execution a p} (e : Empty (d.state t)) (busy : (d.state t).phase.busy = true)
    (quiet : (d.state t).captures = false) : (d.state (t + 1)).rx.Contents [] := by
  rw [ticking d busy]
  have noData : (d.state t).enginePush = .none := by
    simp [State.enginePush, State.timeoutChunk, e.1, State.emittingCapture, quiet]
  change ((d.state t).rx.tick _ _).Contents []
  rw [noData]
  have tick := e.2.2.tick _ _ none ((d.state t).hostPop (d.input t))
  simpa [Program.Streaming.Queue.traceTick, Program.Streaming.Queue.willPush] using tick

private theorem listens (w : Listening (d.state (t + 2))) :
    let s := d.state (t + 3)
    if inputs d t = (false, true) then Fetch s 1 ∧ s.remaining = 1 ∧ Empty s
    else Listening s := by
  have seen : (d.state (t + 2)).waitReady = decide (inputs d t = (false, true)) := by
    rw [State.waitReady, w.2.2.1, sampling, matchY]
    rfl
  obtain ⟨ph, pc, op, n, e⟩ := w
  have busy : (d.state (t + 2)).phase.busy = true := by simp [ph, Phase.busy]
  have keep := Empty.noPush (d := d) e busy (by simp [State.captures, op, gate, Instruction.isStream])
  simp only [ticking d busy] at keep ⊢
  by_cases hit : inputs d t = (false, true)
  all_goals simp [Fetch, Listening, Empty, clock, engine, ph, pc, op, seen, hit, n,
    e.1, e.2.1, gate, Instruction.isStream, Instruction.guard, WaitLimit.expires]
  all_goals exact keep

theorem listen (w : Listening (d.state (t + 2))) (miss : inputs d t ≠ (false, true)) :
    Listening (d.state (t + 3)) := by
  simpa only [if_neg miss] using listens w

private def Sampling (s : State a) (ph : Phase) : Prop :=
  s.phase = ph ∧ s.pc = 1 ∧ s.current = sample ∧ s.remaining = 1 ∧ Empty s

private theorem fetchSample (cut : Fetch (d.state t) 1) (n : (d.state t).remaining = 1)
    (e : Empty (d.state t)) : Sampling (d.state (t + 1)) .boundary := by
  have busy : (d.state t).phase.busy = true := by simp [cut.1, Phase.busy]
  have keep := Empty.noPush (d := d) e busy (by simp [State.captures, cut.1])
  have row : detector.program.fetch 1 = some sample := detector.program_fetch 1 (by simp [readerCode])
  rw [ticking d busy] at keep ⊢
  simp [Sampling, Empty, clock, engine, cut.1, cut.2, n, row, sample, e.1, e.2.1]
  exact keep

private theorem reserveSample (w : Sampling (d.state t) .boundary) :
    Sampling (d.state (t + 1)) .low ∧ (d.state (t + 1)).countdown = 0 := by
  obtain ⟨ph, pc, op, n, e⟩ := w
  have busy : (d.state t).phase.busy = true := by simp [ph, Phase.busy]
  have keep := Empty.noPush (d := d) e busy (by simp [State.captures, ph])
  rw [ticking d busy] at keep ⊢
  simp [Sampling, Empty, clock, engine, ph, pc, op, n, e.1, e.2.1, sample, State.canReserve,
    State.txReady, State.rxReady, Instruction.isStream, Instruction.cell, e.room]
  exact keep

def bit (b : Bool) : Program.Streaming.Chunk := ⟨if b then 1 else 0, 0⟩

private theorem captured (w : Sampling (d.state (t + 2)) .low)
    (zero : (d.state (t + 2)).countdown = 0) :
    (d.state (t + 2)).rxEvent = [(inputs d t).1] ∧
    (d.state (t + 2)).enginePush = some (bit (inputs d t).1) := by
  obtain ⟨ph, pc, op, n, used, empty, _⟩ := w
  simp [State.rxEvent, State.captures, sampling, ph, op, n, used, empty, zero, sample,
    Instruction.isStream, Instruction.hasHighGuard, Instruction.cell, State.enginePush,
    State.emittingCapture, State.timedOut, State.capturedWord, inputs, bit]
  split
  all_goals rename_i cond
  all_goals simp [cond]

private theorem stored (w : Sampling (d.state t) .low)
    (push : (d.state t).enginePush = some b) :
    (d.state (t + 1)).rx.Contents [b] := by
  have e := w.2.2.2.2
  have tick := e.2.2.tick _ _ (some b) ((d.state t).hostPop (d.input t))
  rw [ticking d (by simp [w.1, Phase.busy])]
  change ((d.state t).rx.tick _ _).Contents [b]
  rw [push]
  simpa [Program.Streaming.Queue.traceTick, Program.Streaming.Queue.willPush, e.room] using tick

private theorem endSample (w : Sampling (d.state t) .low) (zero : (d.state t).countdown = 0) :
    (d.state (t + 3)).phase = .completed := by
  obtain ⟨ph, pc, op, n, _⟩ := w
  have high : (d.state (t + 1)).phase = .high ∧ (d.state (t + 1)).pc = 1 ∧
      (d.state (t + 1)).remaining = 1 ∧ (d.state (t + 1)).countdown = 0 := by
    rw [ticking d (by simp [ph, Phase.busy])]
    simp [clock, engine, ph, pc, op, n, zero, sample, Instruction.hasHighGuard,
      Instruction.cell, State.enterHigh, State.captureData]
  obtain ⟨top, row, one, last⟩ := high
  have cut : Fetch (d.state (t + 2)) 2 := by
    rw [ticking d (t := t + 1) (by simp [top, Phase.busy])]
    simp [Fetch, clock, engine, top, row, one, last]
  have stop : detector.program.fetch 2 = some .halt := detector.program_fetch 2 (by simp [readerCode])
  exact (halts cut stop).2

def Records (d : Reader a) (t : Nat) (answer : Bool) : Prop :=
  (d.state (t + 5)).rxEvent = [answer] ∧
  (d.state (t + 6)).rx.Contents [bit answer] ∧
  (d.state (t + 8)).phase = .completed

/-- The two edges before the sampler output are included. The word is
in an initially empty FIFO immediately after the low phase, even if
the host requests a pop on that edge. -/
theorem record (w : Listening (d.state (t + 2))) (hit : inputs d t = (false, true)) :
    Records d t (inputs d (t + 3)).1 := by
  have next := listens w
  simp only [if_pos hit] at next
  obtain ⟨cut, n, e⟩ := next
  obtain ⟨sampled, zero⟩ := reserveSample (fetchSample cut n e)
  obtain ⟨out, push⟩ := captured (t := t + 3) sampled zero
  exact ⟨out, stored sampled push, endSample sampled zero⟩

end Pinwheel.Collective.Comparison
