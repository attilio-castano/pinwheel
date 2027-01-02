import Pinwheel.Collective.Pipeline
import Pinwheel.Program.StreamingReadySession

/-! One guarded stream, no queue or counter service. State t is
just before edge t. The ballot is the enable of output 0.
Output 1, if used, goes only to a private probe. -/
namespace Pinwheel.Collective.Seven

open Program.StreamingReady Pipeline

structure Ballot where
  yes : Bool
  probe : Bool := false
  extra : Fin 256 := 7

def Ballot.low (b : Ballot) : Pins :=
  ⟨0, (if b.yes then 1 else 0) ||| (if b.probe then 2 else 0)⟩

def Ballot.high (b : Ballot) : Pins := ⟨0, if b.yes then 1 else 0⟩

def test : Guard := {mask := 3, expected := 0, limit := .misses 0}

def Ballot.row (b : Ballot) : Instruction :=
  .stream {lowDuration := b.extra, lowPins := b.low, highPins := b.high} (some test)

abbrev Device (a : Nat) (b : Ballot) := History a b.row

variable {a f t : Nat} {b : Ballot} {h : Device a b}

structure Start (h : Device a b) (f : Nat) : Prop where
  command : (h.input f).command = 3
  count : (h.input f).startCount = 1
  permit : (h.state f).canStart (h.input f)

def At (s : State a) (b : Ballot) (p : Phase) (k : Nat) (pins : Pins) : Prop :=
  s.current = b.row ∧ s.pc = 0 ∧ s.phase = p ∧ s.remaining = 1 ∧
    s.countdown = BitVec.ofNat 8 k ∧ s.pins = pins

theorem pins (b : Ballot) :
    b.low.levels = 0 ∧ b.low.enabled[0] = b.yes ∧ b.low.enabled[1] = b.probe ∧
      b.high.levels = 0 ∧ b.high.enabled[0] = b.yes ∧ b.high.enabled[1] = false := by
  rcases b with ⟨x,y,k⟩
  cases x <;> cases y <;> simp [Ballot.low, Ballot.high]

theorem words :
    encode (Ballot.row {yes := false}) = 0x404c000000000039#64 ∧
    encode (Ballot.row {yes := true}) = 0x404c000010400039#64 ∧
    encode (Ballot.row {yes := false, probe := true}) = 0x404c000000800039#64 ∧
    encode (Ballot.row {yes := true, probe := true}) = 0x404c000010c00039#64 ∧
    encode .halt = 2#64 := by
  decide +kernel

theorem Start.launched (ok : Start h f) :
    h.state (f+1) = (h.state f).start (image b.row) (h.input f) := by
  rw [h.transition]
  simp [step, (h.runtime f).1, ok.command, ok.permit]

theorem Start.prepared (ok : Start h f) :
    At (h.state (f+2)) b .boundary 0 b.low := by
  rw [ticking h (t := f+1) (by simp [ok.launched, State.start, Phase.busy]), ok.launched]
  simp [At, State.start, clock, engine, ok.count, image, Program.fetch, Program.length,
    Ballot.row, Program.Streaming.Cell.basePins]

theorem Start.reserve (ok : Start h f) :
    At (h.state (f+3)) b .low b.extra.val b.low := by
  obtain ⟨op, pc, ph, rem, _, _⟩ := ok.prepared
  rw [ticking h (t := f+2) (by simp [ph, Phase.busy])]
  simp [At, clock, engine, pc, ph, rem, op, State.canReserve, State.txReady, State.rxReady,
    Ballot.row, Instruction.isStream, Instruction.cell, Program.Streaming.Cell.dataPins,
    Program.Streaming.Cell.basePins, State.lastCell]

theorem Start.held (ok : Start h f) {i : Nat} (le : i ≤ b.extra.val) :
    At (h.state (f+3+i)) b .low (b.extra.val-i) b.low := by
  induction i
  · simpa using ok.reserve
  rename_i i ih
  obtain ⟨op, pc, ph, rem, count, pin⟩ := ih (by omega)
  have nz : BitVec.ofNat 8 (b.extra.val-i) ≠ 0#8 := by
    intro e
    have z := congrArg BitVec.toNat e
    simp at z
    omega
  rw [← Nat.add_assoc, ticking h (t := f+3+i) (by simp [ph, Phase.busy])]
  simp [At, clock, engine, pc, ph, rem, op, count, pin, nz]
  rw [BitVec.sub_eq_iff_eq_add, ← BitVec.ofNat_add, show b.extra.val-(i+1)+1 = b.extra.val-i by omega]

/-- Any nonnegative delay up to the advertised extra clocks still sees the vote. -/
theorem Start.offer (ok : Start h f) (lo : f+2 ≤ t) (hi : t ≤ f+2+b.extra.val) :
    (h.state t).pins = b.low := by
  by_cases e : t = f+2
  · exact e.symm ▸ ok.prepared.2.2.2.2.2
  have p := ok.held (i := t-(f+3)) (by omega)
  rw [show f+3+(t-(f+3)) = t by omega] at p
  exact p.2.2.2.2.2

theorem Start.wait (ok : Start h f) :
    At (h.state (f+2+b.extra.val+2)) b .waiting 0 b.high := by
  have endLow := ok.held (Nat.le_refl _)
  rw [Nat.sub_self] at endLow
  obtain ⟨op, pc, ph, rem, count, _⟩ := endLow
  rw [show f+2+b.extra.val+2 = f+3+b.extra.val+1 by omega,
    ticking h (t := f+3+b.extra.val) (by simp [ph, Phase.busy])]
  simp [At, clock, engine, pc, ph, rem, op, count, State.highPins,
    State.lastCell, Instruction.hasHighGuard, Instruction.isStream, Instruction.guard,
    Instruction.cell, Program.Streaming.Cell.dataPins, Program.Streaming.Cell.basePins,
    Ballot.row, test, WaitLimit.initialCountdown]

end Pinwheel.Collective.Seven
