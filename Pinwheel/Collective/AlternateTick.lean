import Pinwheel.Collective.StrobePulses
import Pinwheel.Collective.OptionsBridge

/-! At the minimum low and high durations a match at raw t
produces a two-clock pulse at t+4, with the next test at t+4.
The last match is a separate case and produces one clock. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i v q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}

abbrev Armed (h : Execution bus p) (t n : Nat) := Waiting veto h t n 0

def driven (h : Execution bus p) (t : Nat) (b : Prop) :=
  (h.state t).pins = if b then veto.pulse else {}

def Sends (h : Execution bus p) (t : Nat) (b : Prop) :=
  ∀ d, d < 2 → driven h (t+d) b

structure Test (h : Execution bus p) (t : Nat) (b : Prop) : Prop where
  first : contact h t = true ↔ b
  later : ¬b → contact h (t+1) = false
  gap : Silent h (t+2) (t+8)

theorem word : encode (veto.word 0) = 0x403c000001c00001#64 := by
  decide +kernel

theorem flash (go : Active veto (h.state t) .boundary n veto.pulse 0 0) :
    Armed h t n ∧ Sends h t True := by
  have ready : Active veto (h.state (t+1)) .low n veto.pulse 0 0 := go.reserve
  refine ⟨ready.back,?_⟩
  intro d lt
  rw [driven,if_pos trivial]
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl|rfl
  · exact go.2.2.2.2.2
  exact ready.2.2.2.2.2

theorem matchAt (go : Armed h t (n+2)) (yes : contact h t) :
    Armed h (t+4) (n+1) ∧ Sends h (t+4) True := by
  exact flash (go.enter yes).next

theorem Test.quiet (seen : Test h t b) (no : ¬b) : Silent h t (t+8) := by
  intro i a c
  by_cases eq : i = t
  · subst i; exact Bool.eq_false_iff.mpr (mt seen.first.mp no)
  by_cases one : i = t+1
  · subst i; exact seen.later no
  exact seen.gap i (by omega) c

theorem Test.step (seen : Test h t b) (go : Armed h t (n+1+Pooling.bit b)) :
    Armed h (t+8) (n+1) ∧ Sends h (t+4) b ∧ (h.state (t+7)).pins = {} := by
  by_cases on : b
  · rw [Pooling.bit,if_pos on] at go
    obtain ⟨next,lit⟩ := matchAt go (seen.first.mpr on)
    have silent : Silent h (t+4) (t+8) := fun _ lo hi => seen.gap _ (by omega) hi
    refine ⟨next.silent (by omega) silent,?_,next.rest (by omega) (by omega) silent⟩
    rwa [propext (iff_true_intro on)]
  rw [Pooling.bit,if_neg on,Nat.add_zero] at go
  have quiet := seen.quiet on
  refine ⟨go.silent (by omega) quiet,?_,go.rest (by omega) (by omega) quiet⟩
  intro d lt
  rw [driven,if_neg on]
  exact go.rest (by omega) (by omega) quiet

end Pinwheel.Collective.Alternate
