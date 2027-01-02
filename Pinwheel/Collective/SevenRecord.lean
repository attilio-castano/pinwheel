import Pinwheel.Collective.SevenWord

/-! A retained decision. HIGH is already driven on entering
the wait. Only a return to LOW at the fetch of HALT is a
positive witness. Any later inspection must precede RELEASE. -/
namespace Pinwheel.Collective.Seven

open Program.StreamingReady Pipeline

variable {a f t u : Nat} {b : Ballot} {h : Device a b}

def Local (s : State a) (yes : Bool) : Prop :=
  s.phase = (if yes then .completed else .fault) ∧
    s.remaining = (if yes then 0 else 1) ∧
    s.pc = (if yes then 1 else 0) ∧ s.pins = {}

def NoRelease (h : Device a b) (t u : Nat) : Prop :=
  ∀ i, t ≤ i → i < u → (h.input i).command ≠ 4

theorem Local.read {s : State a} {yes} (ok : Local s yes) (pending : Bool) (i : Input) :
    let r := s.status pending i
    r.retained = true ∧ r.busy = false ∧ r.fault = !yes := by
  cases yes <;> simp [State.status, ok.1, Phase.busy, Phase.retained]

theorem Local.keep {yes} (ok : Local (h.state t) yes)
    (le : t ≤ u) (no : NoRelease h t u) : Local (h.state u) yes := by
  induction le
  · exact ok
  rename_i u le ih
  obtain ⟨ph, rem, pc, pins⟩ := ih fun i l k => no i l (by omega)
  have release := no u le (by omega)
  obtain ⟨cold, warm⟩ := h.runtime u
  change (h.input u).command ≠ 15#4 at warm
  rw [h.transition]
  change (h.input u).command ≠ 4#4 at release
  cases yes <;> simp [Local, step, cold, warm, release, State.canStart, clock, engine, ph, rem, pc, pins]

private theorem At.ready (ok : At (h.state (t+2)) b .waiting 0 b.high) :
    (h.state (t+2)).waitReady = test.matches (h.input t).rawInputs := by
  simp [State.waitReady, ok.1, Ballot.row, Instruction.guard, sampling]

theorem At.no (ok : At (h.state (t+2)) b .waiting 0 b.high)
    (miss : test.matches (h.input t).rawInputs = false) :
    Local (h.state (t+3)) false := by
  have m := ok.ready.trans miss
  obtain ⟨op, pc, ph, rem, count, _⟩ := ok
  rw [ticking h (t := t+2) (by simp [ph, Phase.busy])]
  simp [Local, clock, engine, ph, m, op, pc, rem, count, Ballot.row, test, Instruction.guard,
    WaitLimit.expires, State.timeoutFault, image]

theorem At.hit (ok : At (h.state (t+2)) b .waiting 0 b.high)
    (hit : test.matches (h.input t).rawInputs = true) :
    At (h.state (t+3)) b .high 0 b.high := by
  have m := ok.ready.trans hit
  obtain ⟨op, pc, ph, rem, count, pin⟩ := ok
  rw [ticking h (t := t+2) (by simp [ph, Phase.busy])]
  simp [At, clock, engine, ph, m, op, pc, rem, pin, Ballot.row, Instruction.isStream,
    Instruction.cell, State.enterHigh, State.captureData]

theorem At.yes (ok : At (h.state t) b .high 0 b.high) :
    (h.state (t+1)).pins = b.low ∧ Local (h.state (t+2)) true := by
  obtain ⟨op, pc, ph, rem, count, pin⟩ := ok
  have next : (h.state (t+1)).phase = .fetch ∧ (h.state (t+1)).pc = 1 ∧
      (h.state (t+1)).remaining = 0 ∧ (h.state (t+1)).pins = b.low := by
    rw [ticking h (by simp [ph, Phase.busy])]
    simp [clock, engine, ph, count, op, pc, rem, Ballot.row, Instruction.isStream,
      State.lastCell, Instruction.cell, Program.Streaming.Cell.basePins]
  obtain ⟨fetch, last, zero, low⟩ := next
  refine ⟨low, ?_⟩
  rw [ticking h (t := t+1) (by simp [fetch, Phase.busy])]
  simp [Local, clock, engine, fetch, last, zero, State.stop, image, Program.fetch, Program.length]

theorem Start.record (ok : Start h f) (whenSample : t = f+2+b.extra.val)
    (after : t+5 ≤ u) (safe : NoRelease h (t+3) u) :
    let yes := test.matches (h.input t).rawInputs
    (h.state (t+2)).pins = b.high ∧
    (h.state (t+4)).pins = (if yes then b.low else {}) ∧ Local (h.state u) yes := by
  have w : At (h.state (t+2)) b .waiting 0 b.high := whenSample.symm ▸ ok.wait
  refine ⟨w.2.2.2.2.2, ?_⟩
  cases answer : test.matches (h.input t).rawInputs
  · have no := w.no answer
    have late := no.keep (u := t+4) (by omega) fun i l r => safe i l (by omega)
    exact ⟨late.2.2.2, no.keep (by omega) safe⟩
  obtain ⟨low, yes⟩ := (w.hit answer).yes
  exact ⟨low, yes.keep after fun i l k => safe i (by omega) k⟩

theorem Start.probe (ok : Start h f) (whenSample : t = f+2+b.extra.val)
    (safe : NoRelease h (t+3) (t+5)) (on : b.probe = true) :
    (h.state (t+2)).pins.enabled[1] = false ∧
    (h.state (t+4)).pins.enabled[1] = test.matches (h.input t).rawInputs := by
  obtain ⟨high, low, _⟩ := ok.record whenSample (Nat.le_refl _) safe
  rw [high, low]
  cases test.matches (h.input t).rawInputs <;> simp [(pins b).2.2.2.2.2, (pins b).2.2.1, on]

end Pinwheel.Collective.Seven
