import Pinwheel.Collective.Ledger
import Pinwheel.Collective.ComparePrograms

/-! One ordinary streaming cell, including its boundary.
Relate step histories and arbitrary interleaved host traffic to the
exact pre-edge pin trace and the bit trace on each side of the FIFO. -/
namespace Pinwheel.Collective.Pipeline

open Program.StreamingReady Comparison

namespace Span

variable {a t n d : Nat} {row : BitVec 7} {p : Program} {h : Execution a p} {c : Cell} {bit high : Bool}

def Ready (s : State a) (c : Cell) (n : Nat) (row : BitVec 7 := 1) : Prop :=
  s.phase = .boundary ∧ s.pc = row ∧ s.current = .stream c none ∧ s.remaining.toNat = n

def Next (s : State a) (c : Cell) (n : Nat) (row : BitVec 7 := 1) : Prop :=
  if n = 0 then s.phase = .fetch ∧ s.pc = row + 1 else Ready s c n row

def Active (s : State a) (c : Cell) (n : Nat) (bit high : Bool) (d : Nat) (row : BitVec 7 := 1) : Prop :=
  s.phase = (if high then .high else .low) ∧ s.pc = row ∧ s.current = .stream c none ∧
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

private theorem enter (pre : Ready (h.state t) c n row)
    (can : (h.state t).canReserve) (data : (c.transmit && (h.state t).selectedTx.data[31]) = bit) :
    Active (h.state (t+1)) c n bit false c.lowDuration.val row ∧
    (l.record (t+1)).captured = (l.record t).captured := by
  obtain ⟨ph, pc, op, rem⟩ := pre
  have busy : (h.state t).phase.busy := by simp [ph, Phase.busy]
  rw [ticking h busy, l.inside busy]
  simp [Active, clock, engine, ph, pc, op, rem, Instruction.cell, Instruction.isStream, can,
    data, last op rem, BitTrace.clock, State.rxEvent, State.captures]

private theorem advance (active : Active (h.state t) c n bit high (d+1) row) :
    Active (h.state (t+1)) c n bit high d row ∧
    (l.record (t+1)).captured = (l.record t).captured ∧
    (l.record (t+1)).consumed = (l.record t).consumed := by
  obtain ⟨ph, pc, op, rem, value, down, out⟩ := active
  have busy : (h.state t).phase.busy := by cases high <;> simp [ph, Phase.busy]
  have nz : (h.state t).countdown ≠ 0#8 := by simp [BitVec.toNat_eq, down]
  rw [ticking h busy, l.keep busy (by cases high <;> simp [ph]), l.inside busy]
  cases high <;> simp [Active, clock, engine, ph, pc, op, rem, value, nz, out, BitTrace.clock,
    State.rxEvent, State.captures]
  all_goals omega

private theorem span (active : Active (h.state t) c n bit high d row) :
    Emits h t (List.replicate (d+1) (c.dataPins high (decide (n = 1)) bit)) ∧
    Active (h.state (t+d)) c n bit high 0 row ∧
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

private theorem rise (low : Active (h.state t) c n bit false 0 row) :
    Active (h.state (t+1)) c n bit true c.highDuration.val row ∧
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

private theorem fall (endAt : Active (h.state t) c (n+1) bit true 0 row) :
    Next (h.state (t+1)) c n row ∧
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
theorem cell (pre : Ready (h.state t) c (n+1) row)
    (can : (h.state t).canReserve) (data : (c.transmit && (h.state t).selectedTx.data[31]) = bit) :
    Emits h (t+1) (pins c (decide (n+1 = 1)) bit) ∧
    Next (h.state (t + size c)) c n row ∧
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

def Space (h : Execution a p) (c : Cell) (t stride n : Nat) :=
  ∀ i, i < n → c.receive → (h.state (t+stride*i)).rxReady

structure Transfer (l : Ledger h) (c : Cell) (t : Nat) (xs : List Bool) (row : BitVec 7)
    (prior : List Bool) : Prop where
  output : ∀ i, ∀ hi : i < xs.length, Emits h (t+size c*i+1)
      (pins c (decide (xs.length = i+1)) xs[i])
  input : ∀ i, i < xs.length →
      let u := t+size c*i
      (l.record (u+size c)).captured =
        (l.record u).captured ++ receive c (h.state (u+1+c.lowDuration.val))
  done : (l.record (t+size c*xs.length)).consumed = prior ++ xs
  next : Next (h.state (t+size c*xs.length)) c 0 row

/-- TX and RX for the same stream, with independent service conditions. -/
theorem duplex (xs prior : List Bool) (tx : c.transmit)
    (pre : Next (h.state t) c xs.length row) (used : (l.record t).consumed = prior)
    (ready : l.Supplied t (size c) prior xs) (space : Space h c t (size c) xs.length) :
    Transfer l c t xs row prior := by
  induction xs generalizing t prior
  · exact ⟨fun _ hi => by simp at hi, fun _ hi => by simp at hi, by simpa using used, by simpa using pre⟩
  rename_i b xs ih
  have cut : Ready (h.state t) c (xs.length+1) row := by simpa [Next] using pre
  have op := cut.2.2.1
  obtain ⟨can, first, more⟩ := l.selectReady (t := t) (b := b) (by rw [used]; exact ready.head)
    cut.1 (by rw [op]; rfl) (by rw [op]; exact tx) (by
      cases x : c.receive
      · simp [State.rxReady, op, Instruction.cell, x]
      simpa using space 0 (by simp) x)
  obtain ⟨bits, next, sample, count⟩ := cell l cut can (bit := b) (by simpa [tx] using first)
  rw [more,used] at count
  have shift (j : Nat) : t+size c*(j+1) = t+size c+size c*j := by rw [Nat.mul_succ]; omega
  have later : Space h c (t+size c) (size c) xs.length := by
    intro i ok
    rw [← shift]
    exact space _ (by simpa using ok)
  obtain ⟨sent, received, done, last⟩ := ih _ next count ready.tail later
  refine ⟨?_, ?_, by simpa [shift] using done, by simpa [shift] using last⟩
  · intro i bound
    cases i
    · simpa using bits
    rename_i i
    simpa [shift] using sent i (Nat.lt_of_succ_lt_succ bound)
  intro i bound
  cases i
  · simpa using sample
  rename_i i
  simpa [shift] using received i (Nat.lt_of_succ_lt_succ bound)

/-- Refill at any chunk boundaries. The ledger bounds *when*
each next bit must have been accepted. Last-cell pins are explicit. -/
theorem transmit (xs prior : List Bool)
    (tx : c.transmit) (rx : c.receive = false)
    (pre : Next (h.state t) c xs.length row)
    (used : (l.record t).consumed = prior)
    (ready : l.Supplied t (size c) prior xs) :
    (∀ i (ok : i < xs.length), Emits h (t+size c*i+1)
      (pins c (decide (xs.length = i+1)) xs[i])) ∧
    (l.record (t+size c*xs.length)).consumed = prior ++ xs ∧
    Next (h.state (t+size c*xs.length)) c 0 row := by
  have full := duplex l xs prior tx pre used ready (fun _ _ y => by simp [rx] at y)
  exact ⟨full.output, full.done, full.next⟩

/-- Stable output until the initial reservation. A last-cell override is allowed. -/
theorem prime {f b : Nat} (cut : (h.state f).phase = .fetch ∧ (h.state f).pc = row)
    (code : p.fetch row.toNat = some (.stream c none))
    (len : (h.state f).remaining.toNat = n) (pos : 0 < n)
    (blocked : ∀ i, f < i → i < b → (h.state i).phase = .boundary →
      (h.state i).canReserve = false) (lo : f+1 ≤ t) (hi : t ≤ b) :
    Ready (h.state t) c n row ∧ (h.state t).pins = c.basePins false (decide (n = 1)) := by
  induction lo
  · have nz : (h.state f).remaining ≠ 0#16 := by simp [BitVec.toNat_eq, len, Nat.ne_of_gt pos]
    rw [ticking h (by simp [cut.1, Phase.busy])]
    simp [Ready, clock, engine, cut.1, cut.2, code, nz, len]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, BitVec.toNat_eq, len, decide_eq_true_iff]
    rfl
  rename_i i low ih
  obtain ⟨⟨ph, pc, op, rem⟩, pins⟩ := ih (by omega)
  have no := blocked i low hi ph
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [Ready, clock, engine, ph, pc, op, rem, pins, no]

end Span
end Pinwheel.Collective.Pipeline
