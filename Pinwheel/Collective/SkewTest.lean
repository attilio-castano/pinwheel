import Pinwheel.Collective.AlternateAssignment

/-! One opportunity in each 12 ticks. Signals can
be late by a tick. The first possible hit is at t
and a positive test is guaranteed at t+1. -/
namespace Pinwheel.Collective.Skew

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i v q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}

abbrev Armed (h : Execution bus p) (t n : Nat) := Waiting veto h t n

def Shows (h : Execution bus p) (t : Nat) (b : Prop) :=
  ∀ i, t ≤ i+1 → i ≤ t+2 → Alternate.driven h i b

structure Test (h : Execution bus p) (t : Nat) (b : Prop) : Prop where
  core : b → contact h (t+1)
  block : ¬b → Silent h t (t+3)
  gap : Silent h (t+3) (t+12)

def Fired (h : Execution bus p) (t q n : Nat) :=
  (t = q ∨ t+1 = q) ∧ Armed h q n ∧ contact h q

theorem fires (wait : Armed h t n) (core : contact h (t+1)) :
    ∃ q, Fired h t q n := by
  by_cases first : contact h t
  · exact ⟨t,Or.inl rfl,wait,first⟩
  refine ⟨t+1,Or.inr rfl,wait.silent (by omega) ?_,core⟩
  intro i lo hi
  rw [show i = t by omega]
  exact Bool.eq_false_iff.mpr first

theorem Test.quiet (test : Test h t b) (off : ¬b) : Silent h t (t+12) := by
  intro i lo hi
  by_cases lt : i < t+3
  · exact test.block off i lo lt
  exact test.gap i (by omega) hi

theorem Test.step (test : Test h t b) (w : Armed h t (n+1+Pooling.bit b)) :
    Armed h (t+10) (n+1) ∧ Shows h (t+6) b := by
  by_cases on : b
  · rw [Pooling.bit,if_pos on] at w
    obtain ⟨q,one,wait,hit⟩ := fires w (test.core on)
    obtain ⟨next,lit⟩ := wait.hit hit
    refine ⟨next.silent (by omega) ?_,?_⟩
    · exact fun i lo hi => test.gap i (by omega) (by omega)
    intro i lo hi
    rw [Alternate.driven,if_pos on]
    exact lit i (by omega) (by omega)
  rw [Pooling.bit,if_neg on,Nat.add_zero] at w
  have quiet := test.quiet on
  refine ⟨w.silent (by omega) (fun _ lo hi => quiet _ lo (by omega)),?_⟩
  intro i lo hi
  rw [Alternate.driven,if_neg on]
  exact w.rest (by omega) (by omega) quiet

end Pinwheel.Collective.Skew
