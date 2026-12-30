import Pinwheel.Collective.PairClock

/-! Keep the stream address up to the logical last match. -/
namespace Pinwheel.Collective.Feedback

open Cycle Program.StreamingReady Pipeline PairClock

variable {a t q n : Nat} {p : Program} {h : Execution a p} {d : Profile}

theorem running {s : State a} (ok : d.live s q n) : s.phase.busy = true := by
  rw [ok.2.2.1]
  unfold Profile.stage
  repeat' first | split | rfl

theorem stays {j : BitVec 7} (ok : d.live (h.state t) q n) (pos : 0 < n)
    (pc : (h.state t).pc = j) : (h.state (t+1)).pc = j := by
  rw [ticking h (running ok)]
  obtain ⟨op,_,ph,rem,_,_⟩ := ok
  unfold Profile.stage at ph
  repeat' split at ph
  all_goals simp only [clock,engine,ph,op,Profile.instruction,Instruction.isStream,pc,rem, ↓reduceIte]
  all_goals repeat' split
  all_goals first | exact pc | rfl | grind

theorem startPC {z : Bool} (row : Armed d h t 0)
    (go : (h.input t).rawInputs = pack true z) :
    (h.state (t+4+2)).pc = 1 := by
  have mark : gate.matches (h.input t).rawInputs = true := by rw [go]; cases z <;> rfl
  have pos : 0 < (h.state (t+2)).remaining.toNat :=
    Nat.lt_of_lt_of_le (Nat.succ_pos _) row.fuel
  have fetch : (h.state (t+3)).phase = .fetch ∧ (h.state (t+3)).pc = 1 ∧
      (h.state (t+3)).remaining = (h.state (t+2)).remaining := by
    rw [ticking h (t := t+2) (by simp [row.phase, Phase.busy])]
    simp [clock,engine,row.phase,row.wait,State.waitReady,Instruction.guard,sampling,
      mark,row.pc,Instruction.isStream]
  have nz : (h.state (t+2)).remaining ≠ 0#16 := by
    intro zero
    simp [zero] at pos
  have pc : (h.state (t+4)).pc = 1 := by
    rw [ticking h (t := t+3) (by simp [fetch.1, Phase.busy])]
    simp [clock,engine,fetch.1,fetch.2.1,fetch.2.2,row.row,Profile.instruction,nz]
  have ready := Profile.beginStream row.row row.wait row.phase row.pc rfl pos mark
  have next := Profile.advance (c := d) (t := t+2) (q := d.lo.val+2) (h := h) pos
    (by simpa using ready)
  exact stays next pos (stays ready pos pc)

end Pinwheel.Collective.Feedback
