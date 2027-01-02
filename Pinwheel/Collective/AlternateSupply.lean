import Pinwheel.Collective.AlternateReport

/-! A supplied source. The command is accepted in advance.
Identify the first reservation, service cutoffs and RX space.
Everything else follows from the unguarded transfer theorem. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe

variable {bus t n j i f k d : Nat} {c : Cell} {p : Program} {h : Execution bus p}

def high (h : Execution bus p) (i : Nat) (v : Fin 3) :=
  (h.state i).pins.enabled[v.val] = false

structure Issue (h : Execution bus p) (c : Cell) (t n : Nat) : Prop where
  pos : 0 < n
  cmd : (h.input t).command = 3
  ok : (h.state t).canStart (h.input t)
  count : (h.input t).startCount.toNat = n
  word : p.fetch 0 = some (.stream c none)

structure Source (bus : Nat) where
  chip : Chip bus
  ledger : Ledger chip.run
  bits : List Bool

def Source.data (s : Source bus) (i : Nat) := s.bits[i]?.getD false

structure Served (s : Source bus) (c : Cell) (t n : Nat) : Prop where
  length : s.bits.length = n
  tx : c.transmit
  start : ∃ f, f+8 ≤ t ∧ Issue s.chip.run c f n ∧
    ∀ i, f+1 < i → i < t → (s.chip.run.state i).phase = .boundary →
      (s.chip.run.state i).canReserve = false
  supply : s.ledger.Supplied t (Span.size c) [] s.bits
  space : Span.Space s.chip.run c t (Span.size c) s.bits.length
  halt : Alignment.Final s.chip.run (t+Span.size c*n)

variable {s : Source bus}

theorem Issue.fetch (go : Issue h c f n) :
    (h.state (f+1)).phase = .fetch ∧ (h.state (f+1)).pc = 0 ∧
    (h.state (f+1)).remaining.toNat = n := by
  rw [h.transition]
  simp [Program.StreamingReady.step,(h.runtime f).1,go.cmd,go.ok,State.start,go.count]

theorem Served.ready (go : Served s c t n) (lo : t ≤ i+6) (hi : i ≤ t) :
    Span.Ready (s.chip.run.state i) c n 0 ∧
    (s.chip.run.state i).pins = c.basePins false (decide (n = 1)) := by
  obtain ⟨f,early,start,wait⟩ := go.start
  obtain ⟨phase,pc,left⟩ := start.fetch
  exact Span.prime (h := s.chip.run) (row := 0)
    ⟨phase,pc⟩ start.word left start.pos wait (by omega) hi

theorem Issue.clean (start : Issue h c f n) (l : Ledger h)
    (wait : ∀ i, f+1 < i → i < t → (h.state i).phase = .boundary → (h.state i).canReserve = false)
    (lo : f+1 ≤ i) (hi : i ≤ t) :
    (l.record i).consumed = [] ∧ (l.record i).captured = [] := by
  induction lo
  · simp [Ledger.record,BitTrace.step,(h.runtime f).1,start.cmd,start.ok]
  rename_i j le ih
  obtain ⟨tx,rx⟩ := ih (by omega)
  rcases Nat.eq_or_lt_of_le le with rfl|gt
  · rw [l.inside (by simp [start.fetch.1,Phase.busy])]
    simp [BitTrace.clock,tx,rx,State.txEvent,State.rxEvent,State.consumes,State.captures,start.fetch.1]
  obtain ⟨phase,pc,left⟩ := start.fetch
  have next := (Span.prime (h := h) (row := 0)
    ⟨phase,pc⟩ start.word left start.pos wait gt (by omega)).1.1
  rw [l.inside (by simp [next,Phase.busy])]
  simp [BitTrace.clock,tx,rx,State.txEvent,State.rxEvent,State.consumes,State.captures,next,
    wait j gt (by omega) next]

theorem Served.pristine (go : Served s c t n) :
    (s.ledger.record t).consumed = [] ∧ (s.ledger.record t).captured = [] := by
  obtain ⟨f,early,start,wait⟩ := go.start
  exact start.clean _ wait (by omega) (Nat.le_refl _)

theorem Served.run (go : Served s c t n) : Span.Transfer s.ledger c t s.bits 0 [] := by
  apply Span.duplex s.ledger _ _ go.tx _ go.pristine.1 go.supply go.space
  obtain ⟨_,_,start,_⟩ := go.start
  rw [Span.Next,go.length,if_neg (Nat.ne_of_gt start.pos)]
  exact (go.ready (by omega) (Nat.le_refl _)).1

theorem Served.rest (go : Served s c t n) (after : t+Span.size c*n < i) :
    (s.chip.run.state i).pins = {} := by
  have cut := go.run.next
  rw [go.length] at cut
  obtain ⟨pins,phase⟩ := Comparison.halts (h := s.chip.run) (t := t+Span.size c*n) cut go.halt.last
  exact (idleAfter (h := s.chip.run) (t := t+Span.size c*n+1) (Or.inl phase) pins
    (fun j lo _ => go.halt.quiet j (by omega)) after).1.trans go.halt.openPin

end Pinwheel.Collective.Alternate
