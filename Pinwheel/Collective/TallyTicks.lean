import Pinwheel.Collective.TallyRuns

/-! Count the raw hit predicates, beginning eligible and ending eligible after a blank. -/
namespace Pinwheel.Collective.Tally

variable {a b : Bool} {w v : List Bool} {α : Type} {u : List α} {f g : α → Bool}

open Cycle (act hits)

def waveform : List Bool → List Bool
  | [] => [false,false,false,false]
  | b::w => b :: b :: b :: false :: waveform w

theorem four (w : List Bool) : (hits 4 0 (waveform w) : Int) = C w ∧ act 4 (waveform w) 0 = 0 := by
  induction w
  · decide
  rename_i b w ih
  rw [waveform]
  cases b <;> simp [hits,Cycle.cons,Cycle.tick,ih.1,ih.2]
  omega

theorem eight (w : List Bool) : (hits 8 0 (waveform w) : Int) = Y w ∧ act 8 (waveform w) 0 = 0 := by
  induction w using Y.induct
  · decide
  · decide
  · rename_i b w ih
    rw [waveform,waveform,trueY]
    simp [hits,Cycle.cons,Cycle.tick,ih.1,ih.2]
  rename_i w ih
  rw [waveform]
  simp [hits,Cycle.cons,Cycle.tick,ih.1,ih.2]

theorem waveLength (w : List Bool) : (waveform w).length = 4*(w.length+1) := by
  induction w
  · decide
  rename_i b w ih
  rw [waveform]
  simp [ih]
  omega

end Pinwheel.Collective.Tally
