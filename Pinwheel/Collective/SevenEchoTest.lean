import Pinwheel.Collective.SevenEcho

/-! The first true guard is a commitment. Finishing it on a two-cell
stream leaves one boundary tick before the remaining vote appears. -/
namespace Pinwheel.Collective.Seven

namespace Echo
open Program.StreamingReady Pipeline

variable {a f t u d i : Nat} {k : Fin 256} {h : Run a k} {q : Cell} {z : Pins} {x : Bool}

def Quiet (h : Run a k) (t u : Nat) := ∀ i, t ≤ i → i < u → (h.input i).command ≠ 4#4

def Terminal (s : State a) (y : Bool) :=
  s.phase = (if y then .completed else .fault) ∧ s.pins = {}

def sees (h : Run a k) (t : Nat) := test.matches (h.input t).rawInputs

abbrev Poll (h : Run a k) (t : Nat) (q : Cell) :=
  At k q (h.state (t+2)) .waiting 0 q.drive

theorem Terminal.keep (ok : Terminal (h.state t) x)
    (le : t ≤ u) (quiet : Quiet h t u) : Terminal (h.state u) x := by
  induction le
  · exact ok
  rename_i u le ih
  obtain ⟨ph, pin⟩ := ih fun i l m => quiet i l (by omega)
  have off := quiet u le (by omega)
  obtain ⟨cold, warm⟩ := h.runtime u
  change (h.input u).command ≠ 15#4 at warm
  rw [h.transition]
  cases x <;> simp [Terminal, step, cold, warm, off, State.canStart, clock, engine, ph, pin]

theorem At.poll (ok : At k q (h.state t) .boundary 0 z)
    (voting : q ≠ .tail) : Poll h (t+k.val) q := by
  obtain ⟨op, pc, ph, rem, count, _⟩ := ok.expires
  rw [Poll, ticking h (t := t+k.val+1) (by simp [ph, Phase.busy])]
  cases q <;> simp_all only [ne_eq, not_true_eq_false, Cell.row]
  all_goals simp [At, clock, engine, pc, ph, rem, op, count, State.highPins,
    State.lastCell, Instruction.hasHighGuard, Instruction.isStream, Instruction.guard,
    Instruction.cell, Program.Streaming.Cell.dataPins, Program.Streaming.Cell.basePins,
    Cell.row, Cell.drive, Cell.left, wire, vote, test, WaitLimit.initialCountdown]

theorem Poll.ready (ok : Poll h t q) (voting : q ≠ .tail) :
    (h.state (t+2)).waitReady = sees h t := by
  simp [State.waitReady, ok.1, Cell.row, voting, vote, Instruction.guard, sampling, sees]

theorem Poll.miss (ok : Poll h t q) (voting : q ≠ .tail) (no : sees h t = false) :
    Terminal (h.state (t+3)) false := by
  have m := (ok.ready voting).trans no
  obtain ⟨op, pc, ph, rem, count, _⟩ := ok
  rw [ticking h (t := t+2) (by simp [ph, Phase.busy])]
  simp [Terminal, clock, engine, ph, m, op, count, Cell.row, voting, vote, test, Instruction.guard,
    WaitLimit.expires, State.timeoutFault, code]

theorem Poll.hit (ok : Poll h t q) (voting : q ≠ .tail) (yes : sees h t = true) :
    At k q (h.state (t+3)) .high 0 q.drive := by
  have m := (ok.ready voting).trans yes
  obtain ⟨op, pc, ph, rem, count, pin⟩ := ok
  rw [ticking h (t := t+2) (by simp [ph, Phase.busy])]
  simp [At, clock, engine, ph, m, op, pc, rem, pin, Cell.row, voting, vote, Instruction.isStream,
    Instruction.cell, State.enterHigh, State.captureData]

theorem Poll.again (ok : Poll h t .early) (yes : sees h t = true) :
    At k .last (h.state (t+4)) .boundary 0 (wire false) := by
  obtain ⟨op, pc, ph, rem, count, _⟩ := ok.hit (by decide) yes
  rw [ticking h (t := t+3) (by simp [ph, Phase.busy])]
  simp [At, clock, engine, ph, count, op, pc, rem, Cell.row, Cell.left, Cell.pc,
    Instruction.isStream, vote, wire, State.lastCell, Instruction.cell, Program.Streaming.Cell.basePins]

theorem Poll.extend (ok : Poll h t .last) (yes : sees h t = true) :
    At k .tail (h.state (t+5)) .boundary 0 (wire true) := by
  obtain ⟨op, pc, ph, rem, count, _⟩ := ok.hit (by decide) yes
  have next : (h.state (t+4)).phase = .fetch ∧ (h.state (t+4)).pc = 1 ∧
      (h.state (t+4)).remaining = 0 ∧ (h.state (t+4)).countdown = 0 := by
    rw [ticking h (t := t+3) (by simp [ph, Phase.busy])]
    simp [clock, engine, ph, count, op, pc, rem, Cell.row, Cell.left, Cell.pc,
      Instruction.isStream, vote]
  obtain ⟨fetch, pc1, zero, down⟩ := next
  rw [ticking h (t := t+4) (by simp [fetch, Phase.busy])]
  simp [At, clock, engine, fetch, pc1, zero, down, code, Program.fetch, Program.length,
    sustain, Cell.row, Cell.left, Cell.pc]

end Echo

end Pinwheel.Collective.Seven
