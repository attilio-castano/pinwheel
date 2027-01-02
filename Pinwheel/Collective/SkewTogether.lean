import Pinwheel.Collective.SkewClear

/-! Simultaneous clearing with delayed feedback. Every guard may have a different balance. -/
namespace Pinwheel.Collective.Skew

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i d q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}
variable {A B : Type} {left : A → Chip bus} {right : B → Chip bus}
variable {x : A → Nat} {y : B → Nat}

def Released (left : A → Chip bus) (t : Nat) :=
  ∀ a, Free (left a).run t

structure Clock (left : A → Chip bus) (right : B → Chip bus) (t n : Nat) : Prop where
  core : ∀ j, j ≤ n → Released right (t+10*j) → ∀ a, contact (left a).run (t+10*j+1)
  gap : ∀ j, j < n → ∀ a, Silent (left a).run (t+10*j+7) (t+10*j+10)
  last : ∀ a, Alignment.Final (left a).run t

def Clearing (left : A → Chip bus) (t j : Nat) (x : A → Nat) :=
  ∀ a, Drain (left a).run t (x a) j

def Completed (left : A → Chip bus) (t : Nat) (x : A → Nat) :=
  ∀ a, Ended (left a).run (t+10*x a)

theorem Primed.later (now : Primed h t n) (le : t ≤ i) (gap : Silent h t i) :
    Primed h i n := by
  obtain ⟨f,rfl,wait,first⟩ := now
  have all : Silent h f i := by
    intro j lo hi
    by_cases lt : j < f+2
    · exact first j lo lt
    exact gap j (by omega) hi
  refine ⟨i-2,by omega,wait.silent (by omega) ?_,?_⟩
  · exact fun _ lo hi => all _ lo (by omega)
  exact fun _ lo hi => all _ (by omega) hi

theorem Clearing.free (now : Clearing left t j x) : Released left (t+10*j) := by
  exact fun a => (now a).free

theorem Clearing.next (now : Clearing left t j x) (go : Clock left right t n)
    (fit : ∀ a, x a ≤ n) (le : j ≤ n) (free : Released right (t+10*j)) :
    Clearing left t (j+1) x := by
  intro a
  exact (now a).next (go.last a) (go.core j le free a)
    (fun lt => go.gap j (Nat.lt_of_lt_of_le lt (fit a)) a)

theorem rounds (out : Clock left right t n) (back : Clock right left t n)
    (a : ∀ i, Primed (left i).run t (x i+1)) (b : ∀ i, Primed (right i).run t (y i+1))
    (fit : ∀ i, x i ≤ n) (size : ∀ i, y i ≤ n) :
    ∀ j, j ≤ n+1 → Clearing left t j x ∧ Clearing right t j y := by
  intro j
  induction j
  · exact fun _ => ⟨fun i => ⟨fun _ => a i, fun _ => by omega⟩,
    fun i => ⟨fun _ => b i,fun _ => by omega⟩⟩
  rename_i j ih
  intro lt
  obtain ⟨p,q⟩ := ih (by omega)
  exact ⟨p.next out fit (by omega) q.free,q.next back size (by omega) p.free⟩

theorem finish (out : Clock left right t n) (back : Clock right left t n)
    (a : ∀ i, Primed (left i).run t (x i+1)) (b : ∀ i, Primed (right i).run t (y i+1))
    (fit : ∀ i, x i ≤ n) (size : ∀ i, y i ≤ n) :
    Completed left t x ∧ Completed right t y := by
  have steps := rounds out back a b fit size
  obtain ⟨u,v⟩ := steps _ (Nat.le_refl _)
  exact ⟨fun i => (u i).done (Nat.lt_succ_of_le (fit i)),
    fun i => (v i).done (Nat.lt_succ_of_le (size i))⟩

end Pinwheel.Collective.Skew
