import Pinwheel.Collective.AlternateTick

/-! On B the initial bit is the command's own boundary pulse.
Starting the command eight clocks earlier clears that bit. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i v q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}

structure Start (h : Execution bus p) (f n : Nat) : Prop where
  word : p.fetch 0 = some (veto.word 0)
  cmd : (h.input f).command = 3
  ok : (h.state f).canStart (h.input f)
  size : (h.input f).startCount.toNat = n+1

def Begin (h : Execution bus p) (t n : Nat) :=
  ∃ f, Start h f n ∧ f+10 = t ∧ Silent h (f+2) t

def Seed (h : Execution bus p) (t n : Nat) (b : Prop) :=
  ∃ f, Start h f n ∧ f+(if b then 2 else 10) = t ∧ Silent h (f+2) (t+4)

theorem Start.arm (go : Start h f n) : Armed h (f+2) (n+1) ∧ Sends h (f+2) True := by
  exact flash (command go.word go.cmd go.ok go.size)

theorem Begin.run (go : Begin h t n) : Armed h t (n+1) := by
  obtain ⟨f,start,eq,quiet⟩ := go
  exact start.arm.1.silent (by omega) quiet

theorem Seed.run (go : Seed h t n b) : Armed h (t+4) (n+1) ∧ Sends h t b := by
  obtain ⟨f,start,eq,quiet⟩ := go
  obtain ⟨armed,flash⟩ := start.arm
  by_cases on : b
  · rw [if_pos on] at eq
    refine ⟨armed.silent (by omega) quiet,?_⟩
    rwa [←eq,propext (iff_true_intro on)]
  rw [if_neg on] at eq
  refine ⟨armed.silent (by omega) quiet,?_⟩
  intro d lt
  rw [driven,if_neg on]
  exact armed.rest (by omega) (by omega) quiet

end Pinwheel.Collective.Alternate
