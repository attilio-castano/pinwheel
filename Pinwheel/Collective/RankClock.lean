import Pinwheel.Collective.Pipeline

/-! Pin outputs of one ranking participant. Raw time t is used
by the predicate at t+2. At stride four the last-low enable is
visible twice, on entry to the last cell and on the final fetch. -/
namespace Pinwheel.Collective.Rank

open Program.StreamingReady Pipeline

def both : Guard := {mask := 3, expected := 3}

def count : Instruction := .stream {lastLowEnabled := 1} (some both)

def data (bit : Bool) : Pins := {enabled := if bit then 3 else 1}
def send (bit : Bool) : Pins := {enabled := if bit then 7 else 5}
def announce (bit : Bool) : Instruction :=
  .pulse {lowPins := data bit, highPins := send bit}

def quiet (x : Pins) := x = {} ∨ x = held

def test (h : Execution a p) (t : Nat) := both.matches (h.input t).rawInputs

def Waiting (s : State a) (n : Nat) :=
  s.current = count ∧ s.phase = .waiting ∧ s.pc = 0 ∧ s.remaining.toNat = n ∧
    s.countdown = 0 ∧ s.pins = {}

def Fetch (s : State a) (j : Nat) := s.phase = .fetch ∧ s.pc.toNat = j

def Rest (s : State a) :=
  (s.phase = .completed ∨ s.phase = .free) ∧ s.pins = {}

structure Armed (h : Execution a p) (t n : Nat) : Prop where
  openX : (h.state t).pins = {}
  pending : quiet (h.state (t+1)).pins
  ready : Waiting (h.state (t+2)) (n+1)

structure Image (p : Program) (v : Fin b → Bool) : Prop where
  idle : p.idle = {}
  counter : p.fetch 0 = some count
  size : b ≤ 62
  row : ∀ j : Fin b, p.fetch (1+j.val) = some (announce (v j))
  endRow : p.fetch (1+b) = some .halt

variable {a b t n : Nat} {p : Program} {h : Execution a p} {v : Fin b → Bool}

theorem miss (w : Waiting (h.state (t+2)) n) (no : test h t = false) :
    Waiting (h.state (t+3)) n := by
  obtain ⟨op, ph, pc, rem, cd, pins⟩ := w
  rw [ticking h (t := t+2) (by simp [ph, Phase.busy])]
  simp [test, both] at no
  simp [Waiting, clock, engine, ph, op, pc, rem, cd, pins, State.waitReady, count,
    Instruction.guard, both, sampling, no, WaitLimit.expires, WaitLimit.poll]

def High (s : State a) (n : Nat) :=
  s.current = count ∧ s.phase = .high ∧ s.pc = 0 ∧ s.remaining.toNat = n ∧
    s.countdown = 0 ∧ s.pins = {}

theorem hit (w : Waiting (h.state (t+2)) n) (yes : test h t) :
    High (h.state (t+3)) n := by
  obtain ⟨op, ph, pc, rem, cd, pins⟩ := w
  rw [ticking h (t := t+2) (by simp [ph, Phase.busy])]
  simp [test, both] at yes
  simp [High, clock, engine, ph, op, pc, rem, pins, State.waitReady, count,
    Instruction.guard, both, sampling, yes, Instruction.isStream, State.enterHigh,
    State.captureData, Instruction.cell]

private def Stage (s : State a) (phase : Phase) (n : Nat) (x : Pins) :=
  s.current = count ∧ s.phase = phase ∧ s.pc = 0 ∧ s.remaining.toNat = n ∧
    s.countdown = 0 ∧ s.pins = x

private theorem rewind (go : High (h.state t) (n+2)) :
    Stage (h.state (t+1)) .boundary (n+1) {} := by
  obtain ⟨op, ph, pc, rem, cd, pins⟩ := go
  rw [ticking h (by simp [ph, Phase.busy])]
  have sub := BitVec.toNat_sub_of_le (x := (h.state t).remaining) (y := 1#16)
    (by change 1 ≤ (h.state t).remaining.toNat; omega)
  have ne : (h.state t).remaining ≠ 1#16 := by
    intro e; rw [e] at rem; simp at rem
  simp [Stage, clock, engine, ph, op, pc, cd, count, Instruction.isStream, Instruction.cell,
    State.lastCell, Program.Streaming.Cell.basePins, ne, sub, rem]

private theorem enter (st : Stage (h.state t) .boundary (n+1) {}) :
    Stage (h.state (t+1)) .low (n+1) (if n = 0 then held else {}) := by
  obtain ⟨op, ph, pc, rem, cd, pins⟩ := st
  rw [ticking h (by simp [ph, Phase.busy])]
  have last : (h.state t).remaining = 1#16 ↔ n = 0 := by
    rw [← BitVec.toNat_inj, rem]; simp
  simp [Stage, clock, engine, ph, op, pc, rem, count, State.canReserve,
    State.txReady, State.rxReady, Instruction.isStream, Instruction.cell, State.lastCell,
    Program.Streaming.Cell.dataPins, Program.Streaming.Cell.basePins, held, last]

private theorem settle {x} (st : Stage (h.state t) .low n x) :
    Waiting (h.state (t+1)) n := by
  obtain ⟨op, ph, pc, rem, cd, pins⟩ := st
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [Waiting, clock, engine, ph, op, pc, rem, cd, count, State.highPins, Instruction.guard,
    Instruction.hasHighGuard, Instruction.isStream, Instruction.cell, State.lastCell,
    Program.Streaming.Cell.dataPins, Program.Streaming.Cell.basePins, WaitLimit.initialCountdown, both]

theorem rearm (armed : Armed h t (n+1)) (yes : test h t) :
    Armed h (t+4) n ∧ (h.state (t+3)).pins = {} ∧
      (h.state (t+5)).pins = if n = 0 then held else {} := by
  have active := hit armed.ready yes
  have next := rewind active
  have low := enter next
  exact ⟨⟨next.2.2.2.2.2, by rw [low.2.2.2.2.2]; unfold quiet; split <;> simp, settle low⟩,
    active.2.2.2.2.2, low.2.2.2.2.2⟩

theorem delayed {k : Nat} (w : Waiting (h.state (t+2)) n)
    (no : ∀ j < k, test h (t+j) = false) :
    Waiting (h.state (t+k+2)) n := by
  induction k
  · exact w
  rename_i k ih
  rw [show t+(k+1)+2 = t+k+3 by omega]
  exact miss (ih (fun j hj => no j (by omega))) (no k (by omega))

theorem finish (go : High (h.state t) 1) :
    Fetch (h.state (t+1)) 1 ∧ (h.state (t+1)).pins = held := by
  obtain ⟨op, ph, pc, rem, cd, pins⟩ := go
  rw [ticking h (by simp [ph, Phase.busy])]
  have last : (h.state t).remaining = 1#16 := BitVec.eq_of_toNat_eq rem
  simp [Fetch, clock, engine, ph, op, pc, cd, count, Instruction.isStream, Instruction.cell,
    State.lastCell, Program.Streaming.Cell.basePins, last, held]

structure Pulse (h : Execution a p) (t : Nat) (z : Bool) : Prop where
  first : (h.state (t+1)).pins = data z
  low : (h.state (t+2)).pins = data z
  high : (h.state (t+3)).pins = send z
  last : (h.state (t+4)).pins = data z

def ReadyPulse (s : State a) (i : Nat) (z : Bool) (ph : Phase) :=
  s.pc.toNat = i ∧ s.current = announce z ∧ s.phase = ph ∧
    (ph ≠ .boundary → s.countdown = 0) ∧ s.pins = if ph = .high then send z else data z

variable {j : Nat} {z : Bool}

private theorem load (f : Fetch (h.state t) j) (op : p.fetch j = some (announce z)) :
    ReadyPulse (h.state (t+1)) j z .boundary := by
  obtain ⟨ph, pc⟩ := f
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [ReadyPulse, clock, engine, ph, pc, op, announce]

private theorem beginLow (r : ReadyPulse (h.state t) j z .boundary) :
    ReadyPulse (h.state (t+1)) j z .low := by
  obtain ⟨pc, op, ph, _, _⟩ := r
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [ReadyPulse, clock, engine, ph, pc, op, announce, State.canReserve,
    Instruction.isStream, Instruction.cell]

private theorem beginHigh (r : ReadyPulse (h.state t) j z .low) :
    ReadyPulse (h.state (t+1)) j z .high := by
  obtain ⟨pc, op, ph, timer, _⟩ := r
  have cd := timer (by decide)
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [ReadyPulse, clock, engine, ph, pc, op, cd, announce, State.enterHigh,
    State.highPins, State.captureData, Instruction.hasHighGuard, Instruction.isStream,
    Instruction.cell]

private theorem next (r : ReadyPulse (h.state t) j z .high) (room : j < 63) :
    Fetch (h.state (t+1)) (j+1) ∧ (h.state (t+1)).pins = data z := by
  obtain ⟨pc, op, ph, timer, _⟩ := r
  have cd := timer (by decide)
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [Fetch, clock, engine, ph, pc, op, cd, announce, State.lastCell, Instruction.isStream,
    Instruction.cell, Program.Streaming.Cell.basePins, BitVec.toNat_add]
  omega

theorem pulse (f : Fetch (h.state t) j) (op : p.fetch j = some (announce z)) (room : j < 63) :
    Pulse h t z ∧ Fetch (h.state (t+4)) (j+1) := by
  have w := load f op
  have lo := beginLow w
  have hi := beginHigh lo
  have done := next hi room
  exact ⟨⟨w.2.2.2.2, lo.2.2.2.2, hi.2.2.2.2, done.2⟩, done.1⟩

theorem halt (f : Fetch (h.state t) j) (last : p.fetch j = some .halt) (idle : p.idle = {}) :
    Rest (h.state (t+1)) := by
  obtain ⟨ph, pc⟩ := f
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [Rest, clock, engine, ph, pc, last, State.stop, idle]

theorem still (r : Rest (h.state t)) (idle : p.idle = {}) (no : (h.input t).command ≠ 3) :
    Rest (h.state (t+1)) := by
  obtain ⟨ph, pin⟩ := r
  have init := (h.runtime t).1
  have warm := (h.runtime t).2
  rw [h.transition]
  simp only [step, init, Bool.false_eq_true, if_false, Bool.and_eq_true, beq_iff_eq,
    warm, no, false_and]
  split
  · simp [Rest, State.release, idle]
  rcases ph with ph | ph <;> simp [Rest, clock, engine, ph, pin]

theorem parked (r : Rest (h.state t)) (idle : p.idle = {})
    (no : ∀ i ≥ t, (h.input i).command ≠ 3) (j : Nat) :
    Rest (h.state (t+j)) := by
  induction j
  · exact r
  rename_i j ih
  exact still ih idle (no (t+j) (by omega))

def release (t b : Nat) := t+5+4*b

structure Frame (h : Execution a p) (t : Nat) (v : Fin b → Bool) : Prop where
  enter : (h.state (t+3)).pins = {}
  mark : (h.state (t+4)).pins = held
  pulse : ∀ i : Fin b, Pulse h (t+4+4*i.val) (v i)
  endState : Rest (h.state (release t b))

theorem announce_all (image : Image p v) (w : Armed h t 0) (yes : test h t) :
    Frame h t v := by
  have active := hit w.ready yes
  have last := finish active
  have allRows : ∀ k ≤ b, Fetch (h.state (t+4+4*k)) (1+k) := by
    intro k upper
    induction k
    · exact last.1
    rename_i k ih
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (pulse (ih (by omega)) (image.row ⟨k, upper⟩) (by have := image.size; omega)).2
  refine ⟨active.2.2.2.2.2, last.2, ?_, ?_⟩
  · intro i
    exact (pulse (allRows _ (Nat.le_of_lt i.isLt)) (image.row i) (by have := image.size; omega)).1
  rw [release, show t+5+4*b = t+4+4*b+1 by omega]
  exact halt (allRows b (Nat.le_refl _)) image.endRow image.idle

def pulseAt (t j : Nat) := t+7+4*j

theorem Frame.during (out : Frame h t v) (i : Fin b) {u : Nat}
    (lo : t+5+4*i.val ≤ u) (hi : u < t+5+4*(i.val+1)) :
    (h.state u).pins = if u = pulseAt t i.val then send (v i) else data (v i) := by
  have e := out.pulse i
  unfold pulseAt
  split
  · rw [show u = t+4+4*i.val+3 by omega, e.high]
  have cases : u = t+4+4*i.val+1 ∨ u = t+4+4*i.val+2 ∨ u = t+4+4*i.val+4 := by omega
  rcases cases with rfl | rfl | rfl
  · exact e.first
  · exact e.low
  exact e.last

theorem position {u : Nat} (lo : t+5 ≤ u) (hi : u < release t b) :
    ∃ i : Fin b, t+5+4*i.val ≤ u ∧ u < t+5+4*(i.val+1) := by
  unfold release at hi
  refine ⟨⟨(u-(t+5))/4, by omega⟩, ?_⟩
  simp only
  omega

theorem Frame.holds (out : Frame h t v) {u : Nat}
    (lo : t+4 ≤ u) (hi : u < release t b) :
    (h.state u).pins.enabled.getLsbD 0 = true := by
  by_cases f : u = t+4
  · rw [f, out.mark]
    decide
  obtain ⟨i, a, z⟩ := position (show t+5 ≤ u by omega) hi
  rw [out.during i a z]
  cases v i <;> split <;> decide

theorem Frame.strobe (out : Frame h t v) {u : Nat}
    (lo : t+4 ≤ u) (hi : u < release t b) :
    (h.state u).pins.enabled.getLsbD 2 = true ↔ ∃ i : Fin b, u = pulseAt t i.val := by
  by_cases f : u = t+4
  · rw [f, out.mark]
    simp [held, pulseAt]
    omega
  obtain ⟨i, a, z⟩ := position (show t+5 ≤ u by omega) hi
  rw [out.during i a z]
  split
  · exact iff_of_true (by cases v i <;> decide) ⟨i, by assumption⟩
  apply iff_of_false (by cases v i <;> decide)
  rintro ⟨k, eq⟩
  unfold pulseAt at *
  omega

theorem Frame.payload (out : Frame h t v) (i : Fin b) {u : Nat}
    (lo : pulseAt t i.val ≤ u+2) (hi : u ≤ pulseAt t i.val+1) :
    (h.state u).pins.enabled.getLsbD 1 = v i := by
  unfold pulseAt at *
  rw [out.during i (by omega) (by omega)]
  cases v i <;> split <;> decide

theorem words : encode count = 0x403c100000000001#64 ∧
    encode (announce false) = 0x50400000#64 ∧ encode (announce true) = 0x70c00000#64 := by
  decide +kernel

end Pinwheel.Collective.Rank
