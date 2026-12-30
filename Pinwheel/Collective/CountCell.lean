import Pinwheel.Collective.Duration
import Pinwheel.Collective.Ledger
import Pinwheel.Collective.WaitClock

/-! A cell that acknowledges itself. The data pin either sinks
or releases. A second pin sinks in the high phase even when all
data pins release. Both are wired back to the comparator. -/
namespace Pinwheel.Collective.Duration

open Program.StreamingReady Comparison Pipeline

abbrev Delay := Fin 256

def cell (d : Delay) : Cell :=
  {lowDuration := d, highPins := sink 2, transmit := true, txEnableMode := true}
def guard : Guard := {mask := 1}
def op (d : Delay) : Instruction := .stream (cell d) (some guard)
def code (d : Delay) : List Instruction := [op d, .halt]

def program (d : Delay) (z : Pins := {}) : Compiled (code d) z :=
  ⟨(code d).map encode, by
    simp [code, op, cell, guard, Supported, supportedFrom, List.countP_cons, Instruction.isStream,
      Instruction.Canonical, Guard.Canonical], rfl⟩

abbrev Node (a : Nat) (d : Delay) (z : Pins) := Execution a (program d z).program

def pins (bit high : Bool) : Pins :=
  sink ((if bit then 0 else 1) ||| (if high then 2 else 0))

variable {z : Pins} {a t u f i n rem : Nat} {d : Delay} {q : Node a d z} {bit : Bool}

theorem words : (program 0).words = [0x4004080420000001, 2] ∧
    (program 2).words = [0x4004080420000011, 2] := by decide +kernel

def At (d : Delay) (s : State a) (n : Nat) :=
  s.phase = (if n = 0 then .fetch else .boundary) ∧
  s.pc = (if n = 0 then 1 else 0) ∧ s.current = op d ∧ s.remaining.toNat = n ∧
  s.pins = {}

def Active (d : Delay) (s : State a) (n : Nat) (bit : Bool) (phase : Phase) :=
  s.phase = phase ∧ s.pc = 0 ∧ s.current = op d ∧ s.remaining.toNat = n ∧
  s.cellBit = bit ∧ s.pins = pins bit (phase != .low)

def Low (d : Delay) (s : State a) (n : Nat) (bit : Bool) (m : Nat) :=
  Active d s n bit .low ∧ s.countdown.toNat = m

def Holding (q : Node a d z) (n : Nat) (bit : Bool) (t : Nat) :=
  Active d (q.state (t+2)) n bit .waiting

private theorem drives (d : Delay) (high last bit : Bool) :
    (cell d).dataPins high last bit = pins bit high := by
  cases high <;> cases last <;> cases bit <;> simp [cell, Program.Streaming.Cell.dataPins,
    Program.Streaming.Cell.basePins, pins, sink]

private theorem initial (d : Delay) (last : Bool) : (cell d).basePins false last = {} := by
  cases last <;> simp [cell, Program.Streaming.Cell.basePins]

variable (l : Ledger q)

theorem reserve (s : At d (q.state t) (n+1))
    (data : ∃ tail, (l.record t).accepted = (l.record t).consumed ++ bit :: tail) :
    Low d (q.state (t+1)) (n+1) bit d.val ∧
    (l.record (t+1)).consumed = (l.record t).consumed ++ [bit] := by
  obtain ⟨ph, pc, instr, len, _⟩ := s
  simp at ph pc
  obtain ⟨can, value, sent⟩ := l.select data ph (by rw [instr]; rfl) (by rw [instr]; rfl) (by rw [instr]; rfl)
  refine ⟨?_, sent⟩
  rw [ticking q (by simp [ph, Phase.busy])]
  simp [Low, Active, clock, engine, ph, pc, instr, can, len, value, op,
    Instruction.isStream, Instruction.cell, drives]
  simp [cell]

private theorem down (s : Low d (q.state t) n bit (rem+1)) :
    Low d (q.state (t+1)) n bit rem := by
  obtain ⟨⟨ph, pc, instr, len, value, output⟩, count⟩ := s
  have nz : (q.state t).countdown ≠ 0#8 := by simp [BitVec.toNat_eq, count]
  rw [ticking q (by simp [ph, Phase.busy])]
  simp [Low, Active, clock, engine, ph, pc, instr, len, value, output, nz]
  omega

theorem during (s : Low d (q.state t) n bit rem) (lo : t ≤ i) (hi : i ≤ t+rem) :
    Low d (q.state i) n bit (t+rem-i) := by
  induction lo
  · simpa using s
  rename_i i lo ih
  have prev := ih (by omega)
  rw [show t+rem-i = t+rem-(i+1)+1 by omega] at prev
  exact down prev

theorem polls (s : Low d (q.state (t+1)) n bit d.val) : Holding q n bit (t+d.val) := by
  have now := during s (i := t+d.val+1) (by omega) (by omega)
  rw [show t+1+d.val-(t+d.val+1) = 0 by omega] at now
  obtain ⟨⟨ph, pc, instr, len, value, _⟩, count⟩ := now
  have zero : (q.state (t+d.val+1)).countdown = 0#8 := BitVec.eq_of_toNat_eq count
  unfold Holding
  rw [ticking q (t := t+d.val+1) (by simp [ph, Phase.busy])]
  simp [Active, clock, engine, ph, pc, instr, len, value, zero, op, State.highPins,
    Instruction.hasHighGuard, Instruction.isStream, Instruction.cell, drives]
  rfl

private theorem miss (s : Holding q n bit t)
    (no : guard.matches (q.input t).rawInputs = false) :
    Holding q n bit (t+1) := by
  obtain ⟨ph, pc, instr, len, value, out⟩ := s
  unfold Holding
  rw [ticking q (t := t+2) (by simp [ph, Phase.busy])]
  simp [Active, clock, engine, ph, pc, instr, len, value, out, State.waitReady, op,
    Instruction.guard, sampling, no, show guard.limit = .unbounded from rfl, WaitLimit.expires]

private theorem hit (s : Holding q n bit t)
    (yes : guard.matches (q.input t).rawInputs) :
    Active d (q.state (t+3)) n bit .high ∧ (q.state (t+3)).countdown = 0 := by
  obtain ⟨ph, pc, instr, len, value, out⟩ := s
  rw [ticking q (t := t+2) (by simp [ph, Phase.busy])]
  simp [Active, clock, engine, ph, pc, instr, len, value, out, State.waitReady, op,
    Instruction.guard, sampling, yes, Instruction.isStream, Instruction.cell,
    State.enterHigh, State.captureData]
  exact ⟨rfl, rfl⟩

private theorem finish (s : Active d (q.state t) (n+1) bit .high)
    (zero : (q.state t).countdown = 0) : At d (q.state (t+1)) n := by
  obtain ⟨ph, pc, instr, len, _⟩ := s
  rw [ticking q (by simp [ph, Phase.busy])]
  cases n <;> simp [At, clock, engine, ph, pc, instr, len, zero, op, Instruction.isStream,
    Instruction.cell, initial]
  all_goals omega

private theorem continuation (s : Holding q n bit f)
    (first : Match q guard f t) (lo : f ≤ i) (hi : i ≤ t) :
    Holding q n bit i := by
  induction lo
  · exact s
  rename_i j le ih
  exact miss (ih (by omega)) (first.2.2 _ le (by omega))

theorem stop (s : At d (q.state t) 0) :
    (q.state t).phase.busy ∧ (q.state (t+1)).phase = .completed ∧ (q.state (t+1)).pins = z := by
  have cut : Fetch (q.state t) 1 := ⟨s.1, s.2.1⟩
  obtain ⟨endPins, done⟩ := halts cut ((program d z).program_fetch 1 (by simp [code]))
  exact ⟨by simp [cut.1, Phase.busy], done, endPins⟩

def Body (q : Node a d z) (bit : Bool) (b t : Nat) : Prop :=
  ∀ i, b < i → i < t+4 → (q.state i).phase.busy ∧ (q.state i).phase ≠ .boundary ∧
    (q.state i).pins = pins bit (decide (b+d.val+2 ≤ i))

theorem body (s : Low d (q.state (f+1)) (n+1) bit d.val)
    (first : Match q guard (f+d.val) t) :
    Body q bit f t ∧ At d (q.state (t+4)) n := by
  have mid (j : Nat) := continuation (i := j) (polls s) first
  obtain ⟨last, zero⟩ := hit (mid t first.1 (Nat.le_refl t)) first.2.1
  refine ⟨?_, finish last zero⟩
  intro j lo hi
  by_cases before : j < f+d.val+2
  · obtain ⟨⟨ph, _, _, _, _, pin⟩, _⟩ := during s (i := j) (by omega) (by omega)
    simp [ph, Phase.busy, pin, Nat.not_le_of_lt before]
  rw [decide_eq_true (Nat.le_of_not_gt before)]
  by_cases e : j = t+3
  · subst j
    exact ⟨by simp [last.1, Phase.busy], by simp [last.1], last.2.2.2.2.2⟩
  obtain ⟨ph, _, _, _, _, pin⟩ := mid (j-2) (by omega) (by omega)
  rw [show j-2+2 = j by omega] at ph pin
  exact ⟨by simp [ph, Phase.busy], by simp [ph], pin⟩

theorem Body.keeps (trace : Body q bit f t) (lo : f < i) (hi : i ≤ t+4) :
    (l.record i).consumed = (l.record (f+1)).consumed := by
  induction lo
  · rfl
  rename_i j low ih
  obtain ⟨busy, held, _⟩ := trace j low hi
  exact (l.keep busy held).trans (ih (by omega))

theorem prime (cut : Fetch (q.state f) 0) (len : (q.state f).remaining.toNat = n+1)
    (blocked : ∀ j, f < j → j < t → (q.state j).phase = .boundary →
      (q.state j).canReserve = false) (lo : f < i) (hi : i ≤ t) :
    At d (q.state i) (n+1) ∧ (l.record i).consumed = (l.record f).consumed := by
  induction lo
  · have nz : (q.state f).remaining ≠ 0#16 := by simp [BitVec.toNat_eq, len]
    have row : (program d z).program.fetch 0 = some (op d) :=
      (program d z).program_fetch 0 (by simp [code])
    have busy : (q.state f).phase.busy := by simp [cut.1, Phase.busy]
    rw [ticking q busy, l.keep busy (by simp [cut.1])]
    simp [At, clock, engine, cut.1, cut.2, row, nz, len, op, initial]
  rename_i j low ih
  obtain ⟨⟨ph, pc, instr, rem, out⟩, used⟩ := ih (by omega)
  simp at ph pc
  have no := blocked j low hi ph
  have busy : (q.state j).phase.busy := by simp [ph, Phase.busy]
  rw [ticking q busy, l.inside busy]
  simp [At, clock, engine, ph, pc, instr, rem, out, no, BitTrace.clock, State.txEvent,
    State.consumes, used]

end Pinwheel.Collective.Duration
