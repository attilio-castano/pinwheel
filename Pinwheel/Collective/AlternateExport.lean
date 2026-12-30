import Pinwheel.Collective.AlternateConnect

/-! The exported RX trace at every accepted RELEASE
after a completed transfer. The ledger is reset on that edge,
so read just before the transition. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe

variable {bus t n j i f q d : Nat} {c : Cell} {p : Program} {h : Execution bus p}
variable {s : Source bus} {mode : Duty}

def Closed (s : Source bus) (t q : Nat) :=
  t < q ∧ (s.chip.run.input q).command = 4 ∧
    (s.chip.run.state q).canRelease (s.chip.run.input q)

def exportAt (s : Source bus) (q : Nat) := (s.ledger.record q).exported

theorem Closed.empty (stop : Closed s t q) :
    exportAt s q = (s.ledger.record q).captured := by
  have clear := stop.2.2
  simp [State.canRelease,State.drained] at clear
  have none : (s.ledger.record q).rxQueued = [] := List.length_eq_zero_iff.mp
    (by simp [(s.ledger.consistent q).2.rxQueue.length,clear])
  rw [exportAt,(s.ledger.consistent q).2.rxOrder,none]
  simp [State.pendingRx,clear,Program.Streaming.Packing.rxBits]

theorem retain (l : Ledger h) (on : Comparison.Fetch (h.state t) 1)
    (stop : Alignment.Final h t) (after : t < q) :
    (h.state q).phase = .free ∨
      ((h.state q).phase = .completed ∧ (l.record q).captured = (l.record t).captured) := by
  induction after
  · refine Or.inr ⟨(Comparison.halts (h := h) (t := t) on stop.last).2,?_⟩
    rw [l.inside (by simp [on.1,Phase.busy])]
    simp [BitTrace.clock,State.rxEvent,State.captures,on.1]
  rename_i i lo ih
  have quiet := stop.quiet i (Nat.le_of_lt lo)
  obtain ⟨cold,warm⟩ := h.runtime i
  rw [h.transition,Ledger.record]
  simp only [step,BitTrace.step,cold,Bool.false_eq_true,if_false,Bool.and_eq_true,beq_iff_eq,
    warm,quiet,false_and]
  split
  · exact Or.inl rfl
  rcases ih with ph|⟨ph,same⟩
  · exact Or.inl (by simp [clock,engine,ph])
  exact Or.inr ⟨by simp [clock,engine,ph],by simp [BitTrace.clock,State.rxEvent,State.captures,ph,same]⟩

theorem Served.exported (go : Served s c t n) (stop : Closed s (t+Span.size c*n) q) :
    exportAt s q = (s.ledger.record (t+Span.size c*n)).captured := by
  rw [stop.empty]
  have cut := go.run.next
  rw [go.length] at cut
  rcases retain s.ledger cut go.halt stop.1 with ph|hit
  · have yes := stop.2.2
    simp [State.canRelease,ph,Phase.retained] at yes
  exact hit.2

end Pinwheel.Collective.Alternate
