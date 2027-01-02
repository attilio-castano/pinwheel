import Pinwheel.Collective.SevenEchoTest

/-! Pulse duration includes fetch of HALT. The very last
reassertion of the pulse's LOW level is still a drive. -/
namespace Pinwheel.Collective.Seven

namespace Echo
open Program.StreamingReady Pipeline

variable {a f t u d i : Nat} {k : Fin 256} {h : Run a k} {q : Cell} {z : Pins} {x : Bool}

theorem At.rise (ok : At k .tail (h.state t) .boundary 0 (wire true)) :
    At k .tail (h.state (t+k.val+2)) .high 0 (wire true) := by
  obtain ⟨op, pc, ph, rem, count, pin⟩ := ok.expires
  rw [ticking h (t := t+k.val+1) (by simp [ph, Phase.busy])]
  simp [At, clock, engine, ph, count, op, pc, rem, Cell.row, sustain, State.enterHigh,
    State.captureData, Instruction.hasHighGuard, State.highPins, Instruction.isStream, Instruction.cell]

theorem At.halt (ok : At k .tail (h.state t) .boundary 0 (wire true)) :
    (h.state (t+k.val+3)).pins = wire true ∧ Terminal (h.state (t+k.val+4)) true := by
  obtain ⟨op, pc, ph, rem, count, pin⟩ := ok.rise
  have last : (h.state (t+k.val+3)).phase = .fetch ∧ (h.state (t+k.val+3)).pc = 2 ∧
      (h.state (t+k.val+3)).pins = wire true := by
    rw [ticking h (t := t+k.val+2) (by simp [ph, Phase.busy])]
    simp [clock, engine, ph, count, op, pc, rem, Cell.row, Cell.left, Cell.pc, sustain,
      Instruction.isStream, Instruction.cell, State.lastCell, Program.Streaming.Cell.basePins]
  obtain ⟨fetch, pc2, low⟩ := last
  refine ⟨low, ?_⟩
  rw [ticking h (t := t+k.val+3) (by simp [fetch, Phase.busy])]
  simp [Terminal, clock, engine, fetch, pc2, code, Program.fetch, Program.length, State.stop]

theorem At.drives (ok : At k .tail (h.state t) .boundary 0 (wire true))
    (lo : t ≤ i) (hi : i ≤ t+k.val+3) : (h.state i).pins = wire true := by
  by_cases left : i = t
  · exact left.symm ▸ ok.2.2.2.2.2
  by_cases last : i = t+k.val+3
  · exact last.symm ▸ ok.halt.1
  by_cases high : i = t+k.val+2
  · exact high.symm ▸ ok.rise.2.2.2.2.2
  exact ok.during (by omega) (by omega)

def second (k : Fin 256) (t : Nat) := t+4+k.val

def deadline (k : Fin 256) (t : Nat) := second k t+5+k.val+4

/-- Before testing for a second time, an honest voter drives
the *first result*, independently of its proposal. -/
theorem Poll.publish (ok : Poll h t (choice x)) (lo : t+5 ≤ i)
    (hi : i ≤ second k t) (safe : Quiet h (t+3) i) :
    (h.state i).pins = wire (sees h t) := by
  cases vote : sees h t
  · have no := ok.miss (by cases x <;> decide) vote
    exact (no.keep (by omega) safe).2
  unfold second at hi
  cases x
  · exact (Poll.again ok vote).during (by omega) (by omega)
  exact (Poll.extend ok vote).drives lo (by omega)

theorem Poll.known (ok : Poll h t .last) (yes : sees h t = true)
    (late : t+5+k.val+4 ≤ u) (safe : Quiet h (t+3) u) : Terminal (h.state u) true := by
  exact (ok.extend yes).halt.2.keep late fun j l r => safe j (by omega) r

/-- Only early cells depend on the next contact. -/
theorem Poll.finish (ok : Poll h t (choice x)) (correct : sees h (second k t) = sees h t)
    (late : deadline k t ≤ u) (safe : Quiet h (t+3) u) :
    Terminal (h.state u) (sees h t) := by
  cases vote : sees h t
  · have no := ok.miss (by cases x <;> decide) vote
    exact no.keep (by unfold deadline second at late; omega) safe
  cases x
  · have repeated := Poll.again ok vote
    have w : Poll h (second k t) .last := repeated.poll (by decide)
    exact w.known (correct.trans vote) late fun j l r => safe j (by unfold second at l; omega) r
  exact Poll.known ok vote (by unfold deadline second at late; omega) safe

end Echo

end Pinwheel.Collective.Seven
