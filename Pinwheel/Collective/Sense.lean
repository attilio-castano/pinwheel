import Pinwheel.Collective.WaitClock
import Pinwheel.Collective.Detectors

/-! A single guarded cell can report a data bit, expose a one-clock
end marker, or both. Separate polling from the final service time.
All times in the interface are measured at the unsynchronized pins. -/
namespace Pinwheel.Collective.Pipeline

open Program.StreamingReady Comparison

structure Sensor where
  guard : Guard
  marker : BitVec 3 := 0
  receive : Bool := false
  top : BitVec 3 := 0
  lead : Fin 256 := 0
  transmit : Bool := false

namespace Sensor

def cell (s : Sensor) : Cell :=
  {lastLowEnabled := s.marker, receive := s.receive, highPins := sink s.top,
   lowDuration := s.lead, transmit := s.transmit, txEnableMode := s.transmit}

def read (s : Sensor) : Instruction := .stream s.cell (some s.guard)

def Waiting (s : Sensor) (st : State a) (j : BitVec 7) :=
  st.phase = .waiting ∧ st.pc = j ∧ st.current = s.read ∧ st.remaining = 1 ∧
    st.pins = sink s.top ∧ Empty st

def High (s : Sensor) (st : State a) (j : BitVec 7) :=
  st.phase = .high ∧ st.pc = j ∧ st.current = s.read ∧ st.remaining = 1 ∧
    st.pins = sink s.top ∧ st.countdown = 0

structure Result (s : Sensor) (h : Execution a p) (j : BitVec 7) (f t : Nat) : Prop where
  holds : ∀ i, f ≤ i → i ≤ t → s.Waiting (h.state (i+2)) j
  active : s.High (h.state (t+3)) j
  before : ∀ i, f+2 ≤ i → i < t+4 → (h.state i).pins = sink s.top
  fetch : Fetch (h.state (t+4)) (j+1)
  marker : (h.state (t+4)).pins = sink s.marker
  records : s.receive →
    (h.state (t+2)).rxEvent = [(h.input t).rawInputs[0]] ∧
    (h.state (t+3)).rx.Contents [bit (h.input t).rawInputs[0]]

variable {a f t : Nat} {p : Program} {h : Execution a p} {s : Sensor} {j : BitVec 7}

private theorem miss (w : s.Waiting (h.state (t+2)) j) (safe : s.guard.limit = .unbounded)
    (no : s.guard.matches (h.input t).rawInputs = false) :
    s.Waiting (h.state (t+3)) j := by
  obtain ⟨ph, pc, op, n, pins, e⟩ := w
  have busy : (h.state (t+2)).phase.busy := by simp [ph, Phase.busy]
  have quiet : (h.state (t+2)).waitReady = false := by
    rw [State.waitReady, op, sampling]
    exact no
  have keep := e.noPush (d := h) busy (by simp [State.captures, ph, quiet])
  rw [ticking h busy] at keep ⊢
  simp [Waiting, Comparison.Empty, clock, engine, ph, pc, op, quiet, n, pins, e.1, e.2.1,
    read, Instruction.guard, safe, WaitLimit.expires]
  exact keep

private theorem hit (w : s.Waiting (h.state (t+2)) j)
    (yes : s.guard.matches (h.input t).rawInputs) :
    s.High (h.state (t+3)) j := by
  obtain ⟨ph, pc, op, n, pins, e⟩ := w
  rw [ticking h (t := t+2) (by simp [ph, Phase.busy])]
  simp [High, clock, engine, ph, pc, op, n, pins, read, cell, State.waitReady,
    Instruction.guard, sampling, yes, Instruction.isStream, Instruction.cell,
    State.enterHigh, State.captureData]

private theorem finish (active : s.High (h.state t) j) :
    Fetch (h.state (t+1)) (j+1) ∧ (h.state (t+1)).pins = sink s.marker := by
  obtain ⟨ph, pc, op, n, _, zero⟩ := active
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [Fetch, clock, engine, ph, pc, op, n, zero, read, cell, Instruction.isStream,
    Instruction.cell, State.lastCell, Program.Streaming.Cell.basePins, sink]

private theorem capture (w : s.Waiting (h.state (t+2)) j)
    (yes : s.guard.matches (h.input t).rawInputs) (rx : s.receive) :
    (h.state (t+2)).rxEvent = [(h.input t).rawInputs[0]] ∧
    (h.state (t+2)).enginePush = some (bit (h.input t).rawInputs[0]) := by
  obtain ⟨ph, _, op, n, _, used, acc, _⟩ := w
  have take : (h.state (t+2)).waitReady := by rw [State.waitReady, op, sampling]; exact yes
  simp [State.rxEvent, State.captures, sampling, ph, op, n, used, acc, take, read, cell,
    rx, Instruction.isStream, Instruction.cell, State.enginePush, State.emittingCapture,
    State.timedOut, State.capturedWord, bit]
  split <;> rfl

private theorem store (w : s.Waiting (h.state t) j) (push : (h.state t).enginePush = some b) :
    (h.state (t+1)).rx.Contents [b] := by
  have e := w.2.2.2.2.2
  have tick := e.2.2.tick _ _ (some b) ((h.state t).hostPop (h.input t))
  rw [ticking h (by simp [w.1, Phase.busy])]
  change ((h.state t).rx.tick _ _).Contents [b]
  rw [push]
  simpa [Program.Streaming.Queue.traceTick, Program.Streaming.Queue.willPush, e.room] using tick

theorem run (cut : s.Waiting (h.state (f+2)) j) (safe : s.guard.limit = .unbounded)
    (first : Match h s.guard f t) : s.Result h j f t := by
  obtain ⟨le, yes, no⟩ := first
  have holds : ∀ i, f ≤ i → i ≤ t → s.Waiting (h.state (i+2)) j := by
    intro i lo hi
    induction lo
    · exact cut
    rename_i i low ih
    exact miss (ih (by omega)) safe (no _ low hi)
  have endAt := holds t le (Nat.le_refl _)
  have active := hit endAt yes
  obtain ⟨done, pins⟩ := finish active
  refine ⟨holds, active, ?_, done, pins, ?_⟩
  · intro i lower upper
    by_cases eq : i = t+3
    · rw [eq]
      exact active.2.2.2.2.1
    rw [show i = i-2+2 by omega]
    exact (holds _ (by omega) (by omega)).2.2.2.2.1
  intro rx
  obtain ⟨event, sent⟩ := capture endAt yes rx
  exact ⟨event, store endAt sent⟩

theorem prepare (cut : Fetch (h.state t) j)
    (row : p.fetch j.toNat = some s.read) (n : (h.state t).remaining = 1)
    (e : Comparison.Empty (h.state t)) :
    (h.state (t+1)).phase = .boundary ∧ (h.state (t+1)).pc = j ∧
    (h.state (t+1)).current = s.read ∧ (h.state (t+1)).remaining = 1 ∧
    (h.state (t+1)).pins = sink s.marker ∧ Comparison.Empty (h.state (t+1)) := by
  have busy : (h.state t).phase.busy := by simp [cut.1, Phase.busy]
  have keep := e.noPush (d := h) busy (by simp [State.captures, cut.1])
  rw [ticking h busy] at keep ⊢
  simp [Comparison.Empty, clock, engine, cut.1, cut.2, row, n, e.1, e.2.1, read, cell,
    Program.Streaming.Cell.basePins, sink]
  exact keep

theorem reserve (untimed : s.transmit = false) (short : s.lead = 0)
    (ph : (h.state t).phase = .boundary) (pc : (h.state t).pc = j)
    (op : (h.state t).current = s.read) (n : (h.state t).remaining = 1)
    (e : Comparison.Empty (h.state t)) :
    (h.state (t+1)).phase = .low ∧ (h.state (t+1)).pc = j ∧
    (h.state (t+1)).current = s.read ∧ (h.state (t+1)).remaining = 1 ∧
    (h.state (t+1)).pins = sink s.marker ∧ (h.state (t+1)).countdown = 0 ∧
    Comparison.Empty (h.state (t+1)) := by
  have busy : (h.state t).phase.busy := by simp [ph, Phase.busy]
  have keep := e.noPush (d := h) busy (by simp [State.captures, ph])
  rw [ticking h busy] at keep ⊢
  simp [Comparison.Empty, clock, engine, ph, pc, op, n, e.1, e.2.1, read, cell, State.lastCell,
    State.canReserve, State.txReady, State.rxReady, Instruction.isStream, Instruction.cell,
    Program.Streaming.Cell.dataPins, Program.Streaming.Cell.basePins, sink, e.room, untimed, short]
  exact keep

private theorem ready (untimed : s.transmit = false)
    (ph : (h.state t).phase = .low) (pc : (h.state t).pc = j)
    (op : (h.state t).current = s.read) (n : (h.state t).remaining = 1)
    (cd : (h.state t).countdown = 0) (e : Comparison.Empty (h.state t)) :
    s.Waiting (h.state (t+1)) j := by
  have busy : (h.state t).phase.busy := by simp [ph, Phase.busy]
  have keep := e.noPush (d := h) busy (by simp [State.captures, ph, op, read, Instruction.hasHighGuard])
  rw [ticking h busy] at keep ⊢
  simp [Waiting, Comparison.Empty, clock, engine, ph, pc, op, n, cd, e.1, e.2.1,
    read, cell, State.highPins, State.lastCell, Instruction.hasHighGuard, Instruction.isStream,
    Instruction.cell, Program.Streaming.Cell.dataPins, Program.Streaming.Cell.basePins, untimed, sink]
  exact keep

theorem arm (cut : Fetch (h.state t) j)
    (row : p.fetch j.toNat = some s.read) (n : (h.state t).remaining = 1)
    (e : Comparison.Empty (h.state t)) (untimed : s.transmit = false := by rfl)
    (short : s.lead = 0 := by rfl) :
    (h.state (t+1)).pins = sink s.marker ∧ (h.state (t+2)).pins = sink s.marker ∧
    s.Waiting (h.state (t+3)) j := by
  obtain ⟨ph, pc, op, one, first, empty⟩ := prepare cut row n e
  obtain ⟨x, y, z, rem, second, cd, still⟩ := reserve untimed short ph pc op one empty
  exact ⟨first, second, ready untimed x y z rem cd still⟩

end Sensor
variable {a t : Nat} {p : Program} {h : Execution a p} {j : BitVec 7} {g : Guard}

structure Single (h : Execution a p) (t : Nat) (j : BitVec 7) : Prop where
  cut : Fetch (h.state t) j
  one : (h.state t).remaining = 1
  empty : Comparison.Empty (h.state t)

theorem Single.skip (start : Single h (t+1) j)
    (op : p.fetch j.toNat = some (.driveWait {} g)) (yes : g.matches (h.input t).rawInputs) :
    Single h (t+3) (j+1) := by
  obtain ⟨⟨ph, pc⟩, one, e⟩ := start
  have busy : (h.state (t+1)).phase.busy := by simp [ph, Phase.busy]
  have keep := e.noPush (d := h) busy (by simp [State.captures, ph])
  have middle : (h.state (t+2)).phase = .waiting ∧ (h.state (t+2)).pc = j ∧
      (h.state (t+2)).current = .driveWait {} g ∧ (h.state (t+2)).remaining = 1 ∧
      Comparison.Empty (h.state (t+2)) := by
    rw [ticking h busy] at keep ⊢
    simp [Comparison.Empty, clock, engine, ph, pc, op, one, e.1, e.2.1]
    exact keep
  obtain ⟨wait, row, instr, rem, empty⟩ := middle
  have later : (h.state (t+2)).phase.busy := by simp [wait, Phase.busy]
  have same := empty.noPush (d := h) later (by simp [State.captures, instr, Instruction.isStream])
  constructor
  all_goals rw [ticking h later] at same ⊢
  all_goals simp [Fetch, Comparison.Empty, clock, engine, wait, row, instr, rem, empty.1,
    empty.2.1, State.waitReady, Instruction.guard, sampling, yes, Instruction.isStream]
  exact same

end Pinwheel.Collective.Pipeline
