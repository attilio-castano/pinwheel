import Pinwheel.Program.StreamingReadyTiming
import Pinwheel.Program.StreamingReadyCompile

/-! The two resident programs in the counted reader, at the Ready step
boundary. State t is just before clock t. A sample taken at t is used
by a predicate at t + 2. -/
namespace Pinwheel.Collective.Pipeline

open Program.StreamingReady

def held : Pins := {enabled := 1}

def poll : Guard := {mask := 2, expected := 2}

def counter : Instruction :=
  .stream {lowDuration := 4, lowPins := held, highPins := held} (some poll)

def reader : Instruction := .stream {receive := true} (some poll)

def image (op : Instruction) : Program :=
  ⟨(Vector.replicate 64 .halt).set 0 op, 1, {}⟩

theorem words :
    encode counter = 0x4028000010400021#64 ∧
    encode reader = 0x4028000800000001#64 ∧
    encode .halt = 2#64 := by decide +kernel

structure Execution (a : Nat) (p : Program) where
  input : Nat → Input
  state : Nat → State a
  runtime : ∀ t, (input t).Runtime
  transition : ∀ t, state (t + 1) = step p (input t) (state t)

abbrev History (a : Nat) (op : Instruction) := Execution a (image op)

variable {a : Nat} {op : Instruction} {p : Program} {t n : Nat}

def At (s : State a) (phase : Phase) (n : Nat) (count : BitVec 8 := 0) : Prop :=
  s.current = counter ∧ s.pc = 0 ∧ s.phase = phase ∧ s.remaining.toNat = n ∧
  s.countdown = count ∧ s.pins = held

theorem At.output {s : State a} {phase : Phase} {d : BitVec 8} (ok : At s phase n d) :
    s.pins = held := ok.2.2.2.2.2

def Armed (s : State a) : Prop :=
  s.phase = .waiting ∧ s.current = reader ∧ s.pc = 0 ∧
    s.remaining = 1 ∧ s.rxUsed = 0 ∧ s.rxPartial = 0

def asserted (h : History a op) (t : Nat) := poll.matches (h.input t).rawInputs

theorem sampling (h : Execution a p) (t : Nat) :
    (h.state (t + 2)).samplerSecond = (h.input t).rawInputs := by
  rw [h.transition (t + 1), (step_samples _ _ _ (h.runtime _)).2]
  rw [h.transition, (step_samples _ _ _ (h.runtime _)).1]

theorem ticking (h : Execution a p) (busy : (h.state t).phase.busy = true) :
    h.state (t + 1) = clock p (h.input t) (h.state t) := by
  rw [h.transition, step_busy_eq_clock _ _ _ (h.runtime _) busy]

variable (c : History a counter)

theorem polling (w : At (c.state (t + 2)) .waiting n) :
    At (c.state (t + 3)) (if asserted c t then .high else .waiting) n := by
  obtain ⟨op, pc, ph, rem, count, pins⟩ := w
  rw [ticking c (t := t + 2) (by simp [ph, Phase.busy])]
  cases ready : asserted c t
  all_goals simp [asserted, poll] at ready
  all_goals simp [At, clock, engine, State.waitReady, ph, op, pc, rem, count, pins, sampling,
    counter, Instruction.guard, ready, poll, Instruction.isStream, State.enterHigh, State.captureData,
    Instruction.cell, WaitLimit.expires, WaitLimit.poll]

private theorem rewind (w : At (c.state t) .high (n + 2)) :
    At (c.state (t + 1)) .boundary (n + 1) := by
  obtain ⟨op, pc, ph, rem, count, pins⟩ := w
  rw [ticking c (by simp [ph, Phase.busy])]
  have diff := BitVec.toNat_sub_of_le (x := (c.state t).remaining) (y := 1#16) (by
    change 1 ≤ (c.state t).remaining.toNat
    omega)
  simp [At, clock, engine, ph, count, op, pc, counter, Instruction.isStream, Instruction.cell,
    Program.Streaming.Cell.basePins, State.lastCell, diff, rem, held]

private theorem reserve (w : At (c.state t) .boundary n) :
    At (c.state (t + 1)) .low n 4 := by
  obtain ⟨op, pc, ph, rem, count, pins⟩ := w
  rw [ticking c (by simp [ph, Phase.busy])]
  simp [At, clock, engine, ph, op, pc, rem, counter, State.canReserve, State.txReady, State.rxReady,
    Instruction.isStream, Instruction.cell, Program.Streaming.Cell.basePins,
    Program.Streaming.Cell.dataPins, held]

private theorem countDown {d : BitVec 8} (w : At (c.state t) .low n d) (nz : d ≠ 0#8) :
    At (c.state (t + 1)) .low n (d - 1) := by
  obtain ⟨op, pc, ph, rem, count, pins⟩ := w
  rw [ticking c (by simp [ph, Phase.busy])]
  simp [At, clock, engine, ph, op, pc, rem, count, pins, nz]

private theorem back (w : At (c.state t) .low n) :
    At (c.state (t + 1)) .waiting n := by
  obtain ⟨op, pc, ph, rem, count, pins⟩ := w
  rw [ticking c (by simp [ph, Phase.busy])]
  simp [At, clock, engine, ph, op, pc, rem, count, counter, State.highPins, State.lastCell,
    Instruction.isStream, Instruction.guard, Instruction.hasHighGuard, Instruction.cell, poll,
    Program.Streaming.Cell.basePins, Program.Streaming.Cell.dataPins, held, WaitLimit.initialCountdown]

/-- A hit with more cells remaining returns to the same waiting state
exactly eight clocks later. The counter output stays low throughout. -/
theorem rearm (w : At (c.state (t + 2)) .waiting (n + 2)) (event : asserted c t = true) :
    At (c.state (t + 8 + 2)) .waiting (n + 1) ∧
      ∀ d : Fin 8, (c.state (t + 2 + d.val)).pins = held := by
  have h := polling c w
  rw [if_pos event] at h
  have b := rewind c h
  have a₄ := reserve c b
  have a₃ := countDown c a₄ (by decide)
  have a₂ := countDown c a₃ (by decide)
  have a₁ := countDown c a₂ (by decide)
  have a₀ := countDown c a₁ (by decide)
  refine ⟨back c a₀, ?_⟩
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨w.output, h.output, b.output, a₄.output, a₃.output, a₂.output, a₁.output, a₀.output, trivial⟩

private theorem fetch (w : At (c.state t) .high 1) :
    (c.state (t + 1)).phase = .fetch ∧ (c.state (t + 1)).pc = 1 ∧
      (c.state (t + 1)).pins = held := by
  obtain ⟨op, pc, ph, rem, count, pins⟩ := w
  rw [ticking c (by simp [ph, Phase.busy])]
  simp [clock, engine, ph, count, op, pc, counter, Instruction.isStream, Instruction.cell,
    Program.Streaming.Cell.basePins, State.lastCell, rem, held]

/-- Last acceptance. The counter releases its output immediately after
edge t + 4, so the first pre-edge input available to the reader is at t + 5. -/
theorem release (w : At (c.state (t + 2)) .waiting 1) (event : asserted c t = true) :
    (c.state (t + 3)).pins = held ∧ (c.state (t + 4)).pins = held ∧
    (c.state (t + 5)).pins = ({} : Pins) ∧ (c.state (t + 5)).phase = .completed := by
  have h := polling c w
  rw [if_pos event] at h
  obtain ⟨ph, pc, pins⟩ := fetch c h
  refine ⟨h.output, pins, ?_⟩
  rw [ticking c (t := t + 4) (by simp [ph, Phase.busy])]
  have endRow : (image counter).fetch 1 = some .halt := by decide +kernel
  simp [clock, engine, ph, pc, endRow, State.stop]
  rfl

variable (r : History a reader)

theorem waiting (w : Armed (r.state (t + 2))) (low : asserted r t = false) :
    (r.state (t + 2)).rxEvent = [] ∧ Armed (r.state (t + 3)) := by
  obtain ⟨ph, op, pc, rem, used, empty⟩ := w
  rw [ticking r (t := t + 2) (by simp [ph, Phase.busy])]
  simp [asserted, poll] at low
  simp [Armed, State.rxEvent, State.captures, State.waitReady, sampling, ph, op, rem, used,
    pc, empty, reader, Instruction.isStream, Instruction.cell, Instruction.guard, poll,
    low, clock, engine, WaitLimit.expires]

def label (r : History a reader) (t : Nat) : Bool := (r.input t).rawInputs[0]

theorem capture (w : Armed (r.state (t + 2))) (go : asserted r t = true) :
    (r.state (t + 2)).rxEvent = [label r t] ∧
    (r.state (t + 2)).enginePush = some ⟨if label r t then 1 else 0, 0⟩ := by
  obtain ⟨ph, op, pc, rem, used, empty⟩ := w
  simp [asserted, poll] at go
  simp [State.rxEvent, State.captures, State.waitReady, sampling, ph, op, rem, used, empty,
    reader, Instruction.isStream, Instruction.cell, Instruction.guard, poll, go,
    State.enginePush, State.emittingCapture, State.timedOut, State.capturedWord, label]
  split
  all_goals rename_i cond
  all_goals simp [cond]

theorem sees_bit (h : History a op) (t : Nat) : asserted h t = (h.input t).rawInputs[1] := by
  have law : ∀ i : BitVec 2, poll.matches i = i[1] := by decide +kernel
  exact law _

theorem reader_stop (w : Armed (r.state (t + 2))) (go : asserted r t = true) :
    (r.state (t + 5)).phase = .completed := by
  obtain ⟨ph, op, pc, rem, used, empty⟩ := w
  have high : (r.state (t + 3)).phase = .high ∧ (r.state (t + 3)).countdown = 0 ∧
      (r.state (t + 3)).pc = 0 ∧ (r.state (t + 3)).remaining = 1 := by
    rw [ticking r (t := t + 2) (by simp [ph, Phase.busy])]
    simp [asserted, poll] at go
    simp [State.waitReady, sampling, ph, op, pc, rem, reader, Instruction.isStream,
      Instruction.cell, Instruction.guard, poll, go, clock, engine, State.enterHigh, State.captureData]
  obtain ⟨h, d, i, n⟩ := high
  have next : (r.state (t + 4)).phase = .fetch ∧ (r.state (t + 4)).pc = 1 := by
    rw [ticking r (t := t + 3) (by simp [h, Phase.busy])]
    simp [clock, engine, h, d, i, n]
  rw [ticking r (t := t + 4) (by simp [next.1, Phase.busy])]
  have endRow : (image reader).fetch 1 = some .halt := by decide +kernel
  simp [clock, engine, next, endRow, State.stop]

end Pinwheel.Collective.Pipeline
