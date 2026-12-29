import Pinwheel.Collective.Ledger
import Pinwheel.Collective.ComparePrograms

/-! One ordinary streaming cell, including its boundary.
Relate step histories and arbitrary interleaved host traffic to the
exact pre-edge pin trace and the bit trace on each side of the FIFO. -/
namespace Pinwheel.Collective.Pipeline

open Program.StreamingReady Comparison

namespace Span

variable {a t n d : Nat} {p : Program} {h : Execution a p} {c : Cell} {bit high : Bool}

def Ready (s : State a) (c : Cell) (n : Nat) : Prop :=
  s.phase = .boundary ∧ s.pc = 1 ∧ s.current = .stream c none ∧ s.remaining.toNat = n

def Next (s : State a) (c : Cell) (n : Nat) : Prop :=
  if n = 0 then s.phase = .fetch ∧ s.pc = 2 else Ready s c n

def Active (s : State a) (c : Cell) (n : Nat) (bit high : Bool) (d : Nat) : Prop :=
  s.phase = (if high then .high else .low) ∧ s.pc = 1 ∧ s.current = .stream c none ∧
  s.remaining.toNat = n ∧ s.cellBit = bit ∧ s.countdown.toNat = d ∧
  s.pins = c.dataPins high (decide (n = 1)) bit

def size (c : Cell) := c.lowDuration.val + c.highDuration.val + 3

def pins (c : Cell) (last bit : Bool) : List Pins :=
  List.replicate (c.lowDuration.val+1) (c.dataPins false last bit) ++
  List.replicate (c.highDuration.val+1) (c.dataPins true last bit) ++
  [c.basePins false last]

variable (l : Ledger h)

private theorem last {s : State a} (op : s.current = .stream c none)
    (rem : s.remaining.toNat = n) : s.lastCell = decide (n = 1) := by
  rw [Bool.eq_iff_iff]
  simp [State.lastCell, op, Instruction.isStream, BitVec.toNat_eq, rem]

private theorem enter (pre : Ready (h.state t) c n)
    (can : (h.state t).canReserve) (data : (c.transmit && (h.state t).selectedTx.data[31]) = bit) :
    Active (h.state (t+1)) c n bit false c.lowDuration.val ∧
    (l.record (t+1)).captured = (l.record t).captured := by
  obtain ⟨ph, pc, op, rem⟩ := pre
  have busy : (h.state t).phase.busy := by simp [ph, Phase.busy]
  rw [ticking h busy, l.inside busy]
  simp [Active, clock, engine, ph, pc, op, rem, Instruction.cell, Instruction.isStream, can,
    data, last op rem, BitTrace.clock, State.rxEvent, State.captures]

private theorem advance (active : Active (h.state t) c n bit high (d+1)) :
    Active (h.state (t+1)) c n bit high d ∧
    (l.record (t+1)).captured = (l.record t).captured ∧
    (l.record (t+1)).consumed = (l.record t).consumed := by
  obtain ⟨ph, pc, op, rem, value, down, out⟩ := active
  have busy : (h.state t).phase.busy := by cases high <;> simp [ph, Phase.busy]
  have nz : (h.state t).countdown ≠ 0#8 := by simp [BitVec.toNat_eq, down]
  rw [ticking h busy, l.keep busy (by cases high <;> simp [ph]), l.inside busy]
  cases high <;> simp [Active, clock, engine, ph, pc, op, rem, value, nz, out, BitTrace.clock,
    State.rxEvent, State.captures]
  all_goals omega

private theorem span (active : Active (h.state t) c n bit high d) :
    Emits h t (List.replicate (d+1) (c.dataPins high (decide (n = 1)) bit)) ∧
    Active (h.state (t+d)) c n bit high 0 ∧
    (l.record (t+d)).captured = (l.record t).captured ∧
    (l.record (t+d)).consumed = (l.record t).consumed := by
  induction d generalizing t
  · exact ⟨⟨active.2.2.2.2.2.2, trivial⟩, active, rfl, rfl⟩
  rename_i d ih
  obtain ⟨step, rx, tx⟩ := advance l active
  obtain ⟨out, endAt, reads, sends⟩ := ih step
  rw [List.replicate_succ, show t + (d+1) = t+1+d by omega]
  exact ⟨⟨active.2.2.2.2.2.2, out⟩, endAt, reads.trans rx, sends.trans tx⟩

def receive (c : Cell) (s : State a) :=
  if c.receive then [s.samplerSecond[c.rxInput.val]] else []

private theorem rise (low : Active (h.state t) c n bit false 0) :
    Active (h.state (t+1)) c n bit true c.highDuration.val ∧
    (l.record (t+1)).captured = (l.record t).captured ++ receive c (h.state t) ∧
    (l.record (t+1)).consumed = (l.record t).consumed := by
  obtain ⟨ph, pc, op, rem, value, down, _⟩ := low
  change (h.state t).phase = .low at ph
  have busy : (h.state t).phase.busy := by simp [ph, Phase.busy]
  have zero : (h.state t).countdown = 0#8 := by simp [BitVec.toNat_eq, down]
  rw [ticking h busy, l.keep busy (by simp [ph]), l.inside busy]
  simp [Active, clock, engine, ph, pc, op, rem, zero, value, State.enterHigh, State.captureData,
    State.highPins, last op rem, Instruction.isStream, Instruction.cell, Instruction.hasHighGuard,
    BitTrace.clock, State.rxEvent, State.captures, receive]

private theorem fall (endAt : Active (h.state t) c (n+1) bit true 0) :
    Next (h.state (t+1)) c n ∧
    (h.state (t+1)).pins = c.basePins false (decide (n+1 = 1)) ∧
    (l.record (t+1)).captured = (l.record t).captured ∧
    (l.record (t+1)).consumed = (l.record t).consumed := by
  obtain ⟨ph, pc, op, rem, _, down, _⟩ := endAt
  change (h.state t).phase = .high at ph
  have busy : (h.state t).phase.busy := by simp [ph, Phase.busy]
  have zero : (h.state t).countdown = 0#8 := by simp [BitVec.toNat_eq, down]
  rw [ticking h busy, l.keep busy (by simp [ph]), l.inside busy]
  cases n <;> simp [Ready, Next, clock, engine, ph, pc, op, rem, zero, last op rem,
    Instruction.isStream, Instruction.cell, BitTrace.clock, State.rxEvent, State.captures]
  omega

/-- A granted boundary at t places the first data drive at pre-edge t+1.
The final drive in this list is the following boundary, including when
the engine advances to FETCH. The receive event is at t+1+lowDuration. -/
theorem cell (pre : Ready (h.state t) c (n+1))
    (can : (h.state t).canReserve) (data : (c.transmit && (h.state t).selectedTx.data[31]) = bit) :
    Emits h (t+1) (pins c (decide (n+1 = 1)) bit) ∧
    Next (h.state (t + size c)) c n ∧
    (l.record (t + size c)).captured =
      (l.record t).captured ++ receive c (h.state (t+1+c.lowDuration.val)) ∧
    (l.record (t + size c)).consumed = (l.record (t+1)).consumed := by
  obtain ⟨low, rx⟩ := enter l pre can data
  obtain ⟨lo, first, r₁, t₁⟩ := span l low
  obtain ⟨high, r₂, t₂⟩ := rise l first
  obtain ⟨hi, second, r₃, t₃⟩ := span l high
  obtain ⟨after, lastPin, r₄, t₄⟩ := fall l second
  rw [show t + size c = t+1+c.lowDuration.val+1+c.highDuration.val+1 by unfold size; omega]
  refine ⟨?_, after, ?_, ?_⟩
  · rw [pins, List.append_assoc]
    apply lo.append
    rw [List.length_replicate, ← Nat.add_assoc]
    apply hi.append
    rw [List.length_replicate, ← Nat.add_assoc]
    exact ⟨lastPin, trivial⟩
  · rw [r₄, r₃, r₂, r₁, rx]
  · rw [t₄, t₃, t₂, t₁]

end Span
end Pinwheel.Collective.Pipeline
