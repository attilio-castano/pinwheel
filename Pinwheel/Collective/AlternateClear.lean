import Pinwheel.Collective.AlternateDrain

/-! Interleave the banks while clearing at double rate.
Only the first bank sampled needs a separate release fact.
All later ones get it from the state of the opposite guards. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i v q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}
variable {A B : Type} {left : A → Chip bus} {right : B → Chip bus}
variable {x : A → Nat} {y : B → Nat}

def Clear (a : A → Chip bus) (t : Nat) :=
  ∀ i, ((a i).run.state t).pins = {}

structure Clock (a : A → Chip bus) (b : B → Chip bus) (t n : Nat) : Prop where
  inputs : ∀ u, u ≤ n → Clear b (t+4*u) → ∀ i, ((a i).run.input (t+4*u)).rawInputs = 3#2
  final : ∀ i, Alignment.Final (a i).run t

def Clearing (a : A → Chip bus) (x : A → Nat) (t u : Nat) :=
  ∀ i, Drain (a i).run t (x i) u

def Off (a : A → Chip bus) (x : A → Nat) (t : Nat) :=
  ∀ i, Fell (a i).run (t+4*x i+4) ∧ Resting (a i).run (t+4*x i+5)

theorem Clearing.advance (now : Clearing left x t j) (clock : Clock left right t n)
    (le : j ≤ n) (free : Clear right (t+4*j)) : Clearing left x t (j+1) := by
  intro i
  apply (now i).next (clock.final i)
  rw [contact,clock.inputs j le free i]
  rfl

theorem Clearing.opens (now : Clearing left x t j) : Clear left (t+4*j+2) := by
  exact fun i => (now i).open

theorem interleave (first : Clock left right t n) (second : Clock right left (t+2) n)
    (beginA : Clearing left x t 0) (beginB : Clearing right y (t+2) 0)
    (free : Clear right t) (le : j ≤ n+1) :
    Clearing left x t j ∧ Clearing right y (t+2) j ∧ Clear right (t+4*j) := by
  induction j
  · exact ⟨beginA,beginB,free⟩
  rename_i j ih
  obtain ⟨a,b,atA⟩ := ih (by omega)
  have atB : Clear left (t+2+4*j) := by rw [show t+2+4*j = t+4*j+2 by omega]; exact a.opens
  refine ⟨a.advance first (by omega) atA,b.advance second (by omega) atB,?_⟩
  rw [show t+4*(j+1) = t+2+4*j+2 by omega]
  exact b.opens

theorem finish (first : Clock left right t n) (second : Clock right left (t+2) n)
    (beginA : ∀ i, Armed (left i).run t (x i+1)) (beginB : ∀ i, Armed (right i).run (t+2) (y i+1))
    (free : Clear right t) (a : ∀ i, x i ≤ n) (b : ∀ i, y i ≤ n) :
    Off left x t ∧ Off right y (t+2) := by
  have l : Clearing left x t 0 := fun i => Drain.start (beginA i)
  have r : Clearing right y (t+2) 0 := fun i => Drain.start (beginB i)
  obtain ⟨u,v,_⟩ := interleave first second l r free (Nat.le_refl _)
  exact ⟨fun i => (u i).done (Nat.lt_succ_of_le (a i)),
    fun i => (v i).done (Nat.lt_succ_of_le (b i))⟩

end Pinwheel.Collective.Alternate
