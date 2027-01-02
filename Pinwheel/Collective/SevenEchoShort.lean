import Pinwheel.Collective.SevenEchoClosed

/-! Sharpness of L ≥ 2 for the shared image. No skew, ideal wires,
one B fault helping only at the first poll. A all yes, B all no. -/
namespace Pinwheel.Collective.Seven

namespace Echo
open Program.StreamingReady Pipeline

variable {a f t u d i : Nat} {k : Fin 256} {h : Run a k} {q : Cell} {z : Pins} {x : Bool}

namespace Short

def run : Trial where
  proposal j := !(bank j)
  fault := some 3
  atFirst := true
  otherwiseSeen _ _ := false
  k := 0

theorem ok (i) : Start (run.device i) 0 (run.proposal i) := by
  constructor <;> rfl

theorem ready (i) : Poll (run.device i) 2 (choice (run.proposal i)) := by
  exact (ok i).entry.poll (by cases run.proposal i <;> decide)

theorem first (i) : sees (run.device i) 2 = true := by
  change test.matches (Election.lineBits (run.send i 2 (run.states 2))) = true
  apply (Election.bits _).read.mpr
  intro s
  cases s
  · refine ⟨0, rfl, ?_⟩
    change ((run.device 0).state 2).pins.enabled[0] = true
    rw [(ok 0).entry.2.2.2.2.2]
    rfl
  exact ⟨3, rfl, rfl⟩

theorem secondMiss (i) : sees (run.device i) 6 = false := by
  change test.matches (Election.lineBits (run.send i 6 (run.states 6))) = false
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨j, bj, low⟩ := ((Election.bits _).read.mp hit) true
  by_cases fault : j = 3
  · subst j
    exact Bool.false_ne_true low
  have no : Poll (run.device j) 2 .early := by
    have p := ready j
    have y : run.proposal j = false := by change (!bank j) = false; simp [bj]
    rw [y] at p
    exact p
  have released : (run.states 6 j).pins = wire false := (no.again (first j)).2.2.2.2.2
  have good : failed run.fault j = false := by simp [failed, run, Ne.symm fault]
  simp [Trial.send, good, released, wire] at low

/-- Participants 1 and 5 are both honest. They retain opposite
answers at the proposed deadline and forever thereafter. -/
theorem split (u : Nat) (late : 15 ≤ u) :
    Terminal (run.states u 0) true ∧ Terminal (run.states u 4) false := by
  have a : Poll (run.device 0) 2 .last := ready 0
  have b : Poll (run.device 4) 2 .early := ready 4
  have repeated : Poll (run.device 4) 6 .last := (b.again (first 4)).poll (by decide)
  have yes := a.known (first 0) (u := u) (by change 11 ≤ u; omega) (run.quiet 0 _ _)
  have no := repeated.miss (by decide) (secondMiss 4)
  exact ⟨yes, no.keep (u := u) (by omega) (run.quiet 4 _ _)⟩

end Short

end Echo

end Pinwheel.Collective.Seven
