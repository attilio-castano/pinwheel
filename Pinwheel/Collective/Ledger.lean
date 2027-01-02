import Pinwheel.Collective.Preloaded

/-! Track bits on both sides of the queues in a Ready history.
In particular a transmitter can refill during a waveform. -/
namespace Pinwheel.Collective.Pipeline

open Program.StreamingReady

variable {a t : Nat} {p : Program} {h : Execution a p}

structure Ledger (h : Execution a p) where
  initial : BitTrace
  structural : (h.state 0).Structural
  related : initial.Related (h.state 0)

namespace Ledger

variable (l : Ledger h)

def record : Nat → BitTrace
  | 0 => l.initial
  | j+1 => (record j).step (h.state j) (h.input j)

theorem consistent (t : Nat) :
    (h.state t).Structural ∧ (l.record t).Related (h.state t) := by
  induction t
  · exact ⟨l.structural, l.related⟩
  rename_i j ih
  rw [h.transition, record]
  exact ⟨step_structural _ _ _ ih.1, ih.2.step _ _ _ _ ih.1⟩

theorem inside (busy : (h.state t).phase.busy) :
    l.record (t+1) = (l.record t).clock (h.state t) (h.input t) := by
  obtain ⟨cold, warm⟩ := h.runtime t
  change (h.input t).command ≠ 15#4 at warm
  cases phase : (h.state t).phase <;> simp [phase, Phase.busy] at busy
  all_goals simp [record, BitTrace.step, cold, warm, State.canStart, State.canRelease, phase, Phase.retained]

/-- The next unconsumed bit is already in the shifter or a queue.
No dependence on the timing or chunk sizes of future pushes. -/
theorem selectReady {b : Bool}
    (accepted : ∃ future, (l.record t).accepted = (l.record t).consumed ++ b :: future)
    (boundary : (h.state t).phase = .boundary)
    (stream : (h.state t).current.isStream)
    (tx : (h.state t).current.cell.transmit)
    (rx : (h.state t).rxReady) :
    (h.state t).canReserve ∧ (h.state t).selectedTx.data[31] = b ∧
    (l.record (t+1)).consumed = (l.record t).consumed ++ [b] := by
  obtain ⟨tail, ordered⟩ := accepted
  have ready : (h.state t).txReady := by
    apply Classical.byContradiction
    intro empty
    simp [State.txReady, Program.Streaming.Queue.readable] at empty
    have none : (l.record t).txQueued = [] := List.length_eq_zero_iff.mp
      (by simp [(l.consistent t).2.txQueue.length, empty])
    have len := congrArg List.length ((l.consistent t).2.txOrder.symm.trans ordered)
    simp [none, State.pendingTx, empty.1.2, Program.Streaming.Packing.txBits] at len
  have can : (h.state t).canReserve := by simp [State.canReserve, ready, rx]
  have row := (l.consistent (t+1)).2.txOrder
  rw [l.inside (by simp [boundary, Phase.busy])] at row
  simp only [BitTrace.clock, State.txEvent, State.consumes, stream, boundary, tx, can,
    ordered, beq_self_eq_true, Bool.true_and, if_true, List.append_assoc, List.cons_append,
    List.nil_append, List.append_cancel_left_eq, List.cons.injEq] at row
  refine ⟨can, row.1.symm, ?_⟩
  rw [l.inside (by simp [boundary, Phase.busy])]
  simp [BitTrace.clock, State.txEvent, State.consumes, boundary, can, stream, tx, row.1]

theorem select {b : Bool}
    (accepted : ∃ future, (l.record t).accepted = (l.record t).consumed ++ b :: future)
    (boundary : (h.state t).phase = .boundary)
    (stream : (h.state t).current.isStream)
    (tx : (h.state t).current.cell.transmit)
    (rx : (h.state t).current.cell.receive = false) :
    (h.state t).canReserve ∧ (h.state t).selectedTx.data[31] = b ∧
    (l.record (t+1)).consumed = (l.record t).consumed ++ [b] := by
  exact l.selectReady accepted boundary stream tx (by simp [State.rxReady, rx])

theorem keep (busy : (h.state t).phase.busy) (body : (h.state t).phase ≠ .boundary) :
    (l.record (t+1)).consumed = (l.record t).consumed := by
  rw [l.inside busy]
  simp [BitTrace.clock, State.txEvent, State.consumes, body]

/-- The first i+1 bits have been accepted by pre-edge t+period*i.
This permits free interleaving of pushes between reservations. -/
def Supplied (t period : Nat) (prior xs : List Bool) : Prop :=
  ∀ i, i < xs.length → prior ++ xs.take (i+1) <+: (l.record (t+period*i)).accepted

variable {l} {b : Bool} {xs prior : List Bool} {period : Nat}

theorem Supplied.head (s : l.Supplied t period prior (b :: xs)) :
    ∃ tail, (l.record t).accepted = prior ++ b :: tail := by
  obtain ⟨tail, eq⟩ := s 0 (by simp)
  exact ⟨tail, by simpa using eq.symm⟩

theorem Supplied.tail (s : l.Supplied t period prior (b :: xs)) :
    l.Supplied (t+period) period (prior ++ [b]) xs := by
  intro i bound
  have step := s (i+1) (by simpa using bound)
  simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm (period*i) period] using step

end Ledger
end Pinwheel.Collective.Pipeline
