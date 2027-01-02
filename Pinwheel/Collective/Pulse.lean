import Pinwheel.Collective.ComparePrograms

/-! Pin timing of any pulse and the two closing pulses. These lemmas
only require the instruction and the current fetch state. -/
namespace Pinwheel.Collective.Comparison

open Program.StreamingReady
open Pipeline

variable {a t : Nat} {p : Program} {h : Execution a p}
variable {pc : BitVec 7} {cell : Cell}

def Fetch (s : State a) (pc : BitVec 7) : Prop := s.phase = .fetch ∧ s.pc = pc

private def Top (s : State a) (pc : BitVec 7) (cell : Cell) : Prop :=
  s.phase = .high ∧ s.pc = pc ∧ s.current = .pulse cell ∧ s.pins = cell.highPins

private def Bottom (s : State a) (pc : BitVec 7) (cell : Cell) : Prop :=
  s.phase = .low ∧ s.pc = pc ∧ s.current = .pulse cell ∧ s.pins = cell.lowPins


private theorem climb (n : Nat) (cut : Bottom (h.state t) pc cell)
    (count : (h.state t).countdown.toNat = n) :
    Emits h t (List.replicate (n+1) cell.lowPins) ∧
    Top (h.state (t+(n+1))) pc cell ∧
    (h.state (t+(n+1))).countdown.toNat = cell.highDuration.val := by
  induction n generalizing t
  · obtain ⟨ph, row, op, pins⟩ := cut
    have zero : (h.state t).countdown = 0#8 := BitVec.eq_of_toNat_eq count
    refine ⟨⟨pins, trivial⟩, ?_⟩
    rw [ticking h (by simp [ph, Phase.busy])]
    simp [Top, clock, engine, ph, row, op, zero, Instruction.isStream, Instruction.hasHighGuard,
      State.enterHigh, State.captureData, State.highPins, Instruction.cell]
  rename_i n ih
  obtain ⟨ph, row, op, pins⟩ := cut
  have nz : (h.state t).countdown ≠ 0#8 := fun eq => by simp [eq] at count
  have next : Bottom (h.state (t+1)) pc cell ∧ (h.state (t+1)).countdown.toNat = n := by
    rw [ticking h (by simp [ph, Phase.busy])]
    simp [Bottom, clock, engine, ph, row, op, pins, nz]
    omega
  obtain ⟨middle, exit⟩ := ih next.1 next.2
  rw [List.replicate_succ, show t+(n+1+1) = t+1+(n+1) by omega]
  exact ⟨⟨pins, middle⟩, exit⟩

private theorem beginPulse (cut : Fetch (h.state t) pc)
    (op : p.fetch pc.toNat = some (.pulse cell)) :
    Emits h (t+1) (List.replicate (cell.lowDuration.val+2) cell.lowPins) ∧
    Top (h.state (t+1+(cell.lowDuration.val+2))) pc cell ∧
    (h.state (t+1+(cell.lowDuration.val+2))).countdown.toNat = cell.highDuration.val := by
  have ready : (h.state (t + 1)).phase = .boundary ∧ (h.state (t + 1)).pc = pc ∧
      (h.state (t + 1)).current = .pulse cell ∧ (h.state (t + 1)).pins = cell.lowPins := by
    rw [ticking h (by simp [cut.1, Phase.busy])]
    simp [clock, engine, cut.1, cut.2, op]
  have low : Bottom (h.state (t+2)) pc cell ∧
      (h.state (t+2)).countdown.toNat = cell.lowDuration.val := by
    rw [ticking h (t := t+1) (by simp [ready.1, Phase.busy])]
    simp [Bottom, clock, engine, ready.1, ready.2.1, ready.2.2.1, State.canReserve,
      Instruction.isStream, Instruction.cell]
  obtain ⟨rest, done⟩ := climb _ low.1 low.2
  rw [List.replicate_succ, show t+1+(cell.lowDuration.val+2) = t+2+(cell.lowDuration.val+1) by omega]
  exact ⟨⟨ready.2.2.2, rest⟩, done⟩

private theorem endPulse (n : Nat) (cut : Top (h.state t) pc cell)
    (count : (h.state t).countdown.toNat = n) :
    Emits h t (List.replicate (n + 1) cell.highPins ++ [cell.lowPins]) ∧
      Fetch (h.state (t + (n + 1))) (pc + 1) := by
  induction n generalizing t
  · obtain ⟨ph, row, op, pins⟩ := cut
    have zero : (h.state t).countdown = 0#8 := BitVec.eq_of_toNat_eq count
    refine ⟨⟨pins, ?_, trivial⟩, ?_⟩
    all_goals rw [ticking h (by simp [ph, Phase.busy])]
    all_goals simp [Fetch, clock, engine, ph, row, op, zero, Instruction.isStream, Instruction.cell,
      State.lastCell, Program.Streaming.Cell.basePins]
  rename_i n ih
  obtain ⟨ph, row, op, pins⟩ := cut
  have nz : (h.state t).countdown ≠ 0#8 := fun eq => by simp [eq] at count
  have top : Top (h.state (t + 1)) pc cell := by
    rw [ticking h (by simp [ph, Phase.busy])]
    simp [Top, clock, engine, ph, row, op, pins, nz]
  have down : (h.state (t + 1)).countdown.toNat = n := by
    rw [h.transition, (step_high_wait _ _ _ (h.runtime _) ph nz).2.1]
    rw [BitVec.toNat_sub_of_le (by
      change 1 ≤ (h.state t).countdown.toNat
      omega), count]
    simp
  obtain ⟨middle, exit⟩ := ih top down
  rw [List.replicate_succ, List.cons_append, show t + (n + 1 + 1) = t + 1 + (n + 1) by omega]
  exact ⟨⟨pins, middle⟩, exit⟩

def fullPulse (cell : Cell) : List Pins :=
  List.replicate (cell.lowDuration.val+2) cell.lowPins ++
    (List.replicate (cell.highDuration.val+1) cell.highPins ++ [cell.lowPins])

theorem emitPulse (cut : Fetch (h.state t) pc)
    (op : p.fetch pc.toNat = some (.pulse cell)) :
    Emits h (t+1) (fullPulse cell) ∧
    Fetch (h.state (t+(cell.lowDuration.val+cell.highDuration.val+4))) (pc+1) := by
  obtain ⟨start, high, count⟩ := beginPulse cut op
  obtain ⟨rest, next⟩ := endPulse _ high count
  refine ⟨start.append ?_, ?_⟩
  · rw [List.length_replicate]
    exact rest
  rw [show t+(cell.lowDuration.val+cell.highDuration.val+4) =
    t+1+(cell.lowDuration.val+2)+(cell.highDuration.val+1) by omega]
  exact next

def pulsePins (cell : Cell) : List Pins :=
  [cell.lowPins, cell.lowPins] ++
    (List.replicate (cell.highDuration.val + 1) cell.highPins ++ [cell.lowPins])

theorem pulse (cut : Fetch (h.state t) pc)
    (op : p.fetch pc.toNat = some (.pulse cell)) (one : cell.lowDuration = 0) :
    Emits h (t + 1) (pulsePins cell) ∧
    Fetch (h.state (t + (cell.highDuration.val + 4))) (pc + 1) := by
  simpa [fullPulse, one, pulsePins, List.replicate_succ] using emitPulse cut op

theorem halts (cut : Fetch (h.state t) pc) (op : p.fetch pc.toNat = some .halt) :
    (h.state (t + 1)).pins = p.idle ∧ (h.state (t + 1)).phase = .completed := by
  rw [ticking h (by simp [cut.1, Phase.busy])]
  simp [clock, engine, cut.1, cut.2, op, State.stop]

def closing (eq : Bool) : List Pins := pulsePins (ask eq) ++ (pulsePins flush ++ [sink 7])

theorem emit_closing {lt eq : Bool} {senderRun : Execution a (sender lt eq).program}
    (cut : Fetch (senderRun.state t) 2) :
    Emits senderRun (t + 1) (closing eq) ∧ (senderRun.state (t + 16)).phase = .completed := by
  have row2 : (sender lt eq).program.fetch 2 = some (.pulse (ask eq)) :=
    (sender lt eq).program_fetch 2 (by simp [senderCode])
  have row3 : (sender lt eq).program.fetch 3 = some (.pulse flush) :=
    (sender lt eq).program_fetch 3 (by simp [senderCode])
  have row4 : (sender lt eq).program.fetch 4 = some .halt :=
    (sender lt eq).program_fetch 4 (by simp [senderCode])
  obtain ⟨first, p3⟩ := pulse cut row2 rfl
  obtain ⟨second, p4⟩ := pulse p3 row3 rfl
  obtain ⟨pins, done⟩ := halts p4 row4
  refine ⟨first.append (second.append ?_), done⟩
  exact ⟨pins, trivial⟩

end Pinwheel.Collective.Comparison
