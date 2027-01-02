import Pinwheel.Collective.SevenNetwork

/-! A resident election program. START count 1 says yes.
Count 2 says no. A successful first poll launches a second
round whose honest drivers all say yes. -/
namespace Pinwheel.Collective.Seven

namespace Echo
open Program.StreamingReady Pipeline

/-- k encodes L - 1. Every device has exactly the same image. -/
def wire (d : Bool) : Pins := ⟨0, if d then 1 else 0⟩

def vote (k : Fin 256) : Instruction :=
  .stream {lowDuration := k, lastLowEnabled := 1, lastHighEnabled := 1} (some test)

def sustain (k : Fin 256) : Instruction :=
  .pulse {lowDuration := k, lowPins := wire true, highPins := wire true}

def code (k : Fin 256) : Program :=
  ⟨((Vector.replicate 64 .halt).set 0 (vote k)).set 1 (sustain k), 2, {}⟩

abbrev Run (a : Nat) (k : Fin 256) := Execution a (code k)

inductive Cell where
  | early | last | tail
  deriving DecidableEq

def Cell.row (q : Cell) (k : Fin 256) := if q = .tail then sustain k else vote k
def Cell.pc (q : Cell) : BitVec 7 := if q = .tail then 1 else 0
def Cell.left (q : Cell) : BitVec 16 :=
  match q with
  | .early => 2
  | .last => 1
  | .tail => 0

def Cell.drive (q : Cell) := wire (decide (q ≠ .early))

def choice (x : Bool) : Cell := if x then .last else .early

def At (k : Fin 256) (q : Cell) (s : State a) (p : Phase) (d : Nat) (z : Pins) : Prop :=
  s.current = q.row k ∧ s.pc = q.pc ∧ s.phase = p ∧ s.remaining = q.left ∧
    s.countdown = BitVec.ofNat 8 d ∧ s.pins = z

variable {a f t u d i : Nat} {k : Fin 256} {h : Run a k} {q : Cell} {z : Pins} {x : Bool}

structure Start (h : Run a k) (f : Nat) (x : Bool) : Prop where
  command : (h.input f).command = 3
  count : (h.input f).startCount = (choice x).left
  permit : (h.state f).canStart (h.input f)

theorem words : encode (vote 7) = 0x404c900000000039#64 ∧
    encode (sustain 7) = 0x10400038#64 ∧ encode .halt = 2#64 := by
  decide +kernel

theorem Start.entry (ok : Start h f x) :
    At k (choice x) (h.state (f+2)) .boundary 0 (wire x) := by
  have started : h.state (f+1) = (h.state f).start (code k) (h.input f) := by
    rw [h.transition]
    simp [step, (h.runtime f).1, ok.command, ok.permit]
  rw [ticking h (t := f+1) (by simp [started, State.start, Phase.busy]), started]
  cases x <;> simp [At, clock, engine, State.start, ok.count, choice, wire, Cell.row, Cell.pc,
    Cell.left, code, Program.fetch, Program.length, vote, Program.Streaming.Cell.basePins]

theorem At.reserve (ok : At k q (h.state t) .boundary 0 z) :
    At k q (h.state (t+1)) .low k.val q.drive := by
  obtain ⟨op, pc, ph, rem, _, _⟩ := ok
  rw [ticking h (by simp [ph, Phase.busy])]
  cases q <;> simp [At, clock, engine, op, pc, ph, rem, Cell.drive, Cell.row, Cell.left,
    wire, vote, sustain, State.canReserve, State.txReady, State.rxReady, State.lastCell,
    Instruction.isStream, Instruction.cell, Program.Streaming.Cell.dataPins,
    Program.Streaming.Cell.basePins]

theorem At.hold (ok : At k q (h.state t) .low k.val q.drive) (le : i ≤ k.val) :
    At k q (h.state (t+i)) .low (k.val-i) q.drive := by
  induction i
  · simpa using ok
  rename_i i ih
  obtain ⟨op, pc, ph, rem, count, pin⟩ := ih (by omega)
  have nz : BitVec.ofNat 8 (k.val-i) ≠ 0#8 := by
    intro e
    have zero := congrArg BitVec.toNat e
    simp at zero
    omega
  rw [← Nat.add_assoc, ticking h (t := t+i) (by simp [ph, Phase.busy])]
  simp [At, clock, engine, pc, ph, rem, op, count, pin, nz]
  rw [BitVec.sub_eq_iff_eq_add, ← BitVec.ofNat_add, show k.val-(i+1)+1 = k.val-i by omega]

theorem At.during (ok : At k q (h.state t) .boundary 0 z)
    (lo : t+1 ≤ i) (hi : i ≤ t+1+k.val) : (h.state i).pins = q.drive := by
  have act := ok.reserve.hold (i := i-(t+1)) (by omega)
  rw [show t+1+(i-(t+1)) = i by omega] at act
  exact act.2.2.2.2.2

theorem At.expires (ok : At k q (h.state t) .boundary 0 z) :
    At k q (h.state (t+k.val+1)) .low 0 q.drive := by
  have act := ok.reserve.hold (i := k.val) (by omega)
  rwa [show t+1+k.val = t+k.val+1 by omega, Nat.sub_self] at act

theorem Start.initial (ok : Start h f x)
    (lo : f+2 ≤ i) (hi : i ≤ f+2+k.val) : (h.state i).pins = wire x := by
  by_cases eq : i = f+2
  · exact eq.symm ▸ ok.entry.2.2.2.2.2
  rw [ok.entry.during (by omega) (by omega)]
  cases x <;> rfl

end Echo

end Pinwheel.Collective.Seven
