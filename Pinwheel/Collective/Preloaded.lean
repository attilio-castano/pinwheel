import Pinwheel.Collective.Pipeline

/-! A sender that has accepted its full payload before launch. The list
witness contains the unconsumed shifter bits followed by the real FIFO
contents. No further pushes, helpful host behavior or per-slot bit oracle
are assumed. -/
namespace Pinwheel.Collective.Pipeline

open Program.StreamingReady

structure Loaded (s : State a) (bits : List Bool) : Prop where
  structural : s.Structural
  full : s.txAccepted = s.total
  stored : ∃ q, s.tx.Contents q ∧ bits = s.pendingTx ++ q.flatMap Program.Streaming.Chunk.txBits

variable {a : Nat} {s : State a} {bits : List Bool} {bit : Bool} {p : Program}
variable {h : Execution a p} {t : Nat}

theorem Loaded.no_more (load : Loaded s bits) (i : Input) : s.hostPush i = none := by
  unfold State.hostPush
  split
  · rename_i guard
    rw [load.full] at guard
    omega
  · rfl

theorem Loaded.flow (load : Loaded s bits) (p : Program) (i : Input) :
    ∃ rest, Loaded (clock p i s) rest ∧ bits = s.txEvent ++ rest := by
  obtain ⟨q, encoded, order⟩ := load.stored
  let tail := s.tx.traceTick q (s.hostPush i) s.enginePop
  refine ⟨(engine p s).pendingTx ++ tail.flatMap Program.Streaming.Chunk.txBits,
    ⟨clock_structural p s i load.structural, ?_, ⟨tail, ?_, rfl⟩⟩, ?_⟩
  · simp [clock, load.no_more i, Program.Streaming.Queue.willPush, engine_total, load.full]
  · exact encoded.tick s.tx q (s.hostPush i) s.enginePop
  · have queue := encoded.flow s.tx q (s.hostPush i) s.enginePop Program.Streaming.Chunk.txBits
    have no : s.tx.willPush (s.hostPush i) = false := by
      simp [load.no_more i, Program.Streaming.Queue.willPush]
    simp only [no, Bool.false_eq_true, ↓reduceIte, List.append_nil] at queue
    rw [order, queue, ← List.append_assoc, engine_tx_flow p s load.structural.txValid, List.append_assoc]

theorem Loaded.ready (load : Loaded s (bit :: bits)) : s.txReady = true := by
  obtain ⟨q, encoded, order⟩ := load.stored
  apply Classical.byContradiction
  intro no
  simp [State.txReady, Program.Streaming.Queue.readable] at no
  have empty : q = [] := List.length_eq_zero_iff.mp (by simp [encoded.length, no.2])
  have len := congrArg List.length order
  simp [empty, State.pendingTx, no.1.2, Program.Streaming.Packing.txBits] at len

theorem Loaded.consume (load : Loaded (h.state t) (bit :: bits))
    (boundary : (h.state t).phase = .boundary)
    (stream : (h.state t).current.isStream = true)
    (tx : (h.state t).current.cell.transmit = true)
    (rx : (h.state t).current.cell.receive = false) :
    (h.state t).canReserve = true ∧ (h.state t).selectedTx.data[31] = bit ∧
      Loaded (h.state (t + 1)) bits := by
  have reserve : (h.state t).canReserve = true := by
    simp [State.canReserve, load.ready, State.rxReady, rx]
  rw [ticking h (by simp [boundary, Phase.busy])]
  obtain ⟨rest, next, order⟩ := load.flow p (h.input t)
  simp [State.txEvent, State.consumes, reserve, stream, boundary, tx] at order
  exact ⟨reserve, order.1.symm, order.2.symm ▸ next⟩

theorem Loaded.keep (load : Loaded (h.state t) bits) (busy : (h.state t).phase.busy = true)
    (inside : (h.state t).phase ≠ .boundary) :
    Loaded (h.state (t + 1)) bits := by
  rw [ticking h busy]
  obtain ⟨rest, next, order⟩ := load.flow p (h.input t)
  simp [State.txEvent, State.consumes, inside] at order
  exact order.symm ▸ next

end Pinwheel.Collective.Pipeline
