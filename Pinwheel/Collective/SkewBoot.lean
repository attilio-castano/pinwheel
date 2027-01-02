import Pinwheel.Collective.SkewHarness

/-! Align the launch of both banks. The hot return
is the first pulse of a command, before any test. -/
namespace Pinwheel.Collective.Skew

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i d q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}
variable {A B : Type} {left : A → Chip bus} {right : B → Chip bus}
variable {x : A → Nat} {y : B → Nat}
open Alternate (Layer balance spent after Path)
variable {L : Layer A B} {R : Layer B A}
variable {z : B → Prop} {w : A → Prop}
variable {u : Nat → A → Prop} {v : Nat → B → Prop}
variable {pa : A → Fin 3} {pb : B → Fin 3} {la : A → B → Lag} {lb : B → A → Lag}
variable {ma : A → Line} {mb : B → Line} {seed : B → Prop}

structure Start (left : A → Chip bus) (right : B → Chip bus) (t n : Nat) (seed : B → Prop) : Prop where
  out : ∀ a, ∃ f, Launch veto (left a).run f n ∧ f+12 = t
  back : ∀ b, ∃ f, Launch veto (right b).run f n ∧ f+(if seed b then 3 else 12) = t

theorem boot (go : Launch veto h f n) (early : f+7 ≤ t)
    (gap : Silent h (f+5) t) : Primed h t (n+1) := by
  refine ⟨t-2,by omega,go.begin.1.silent (by omega) ?_,?_⟩
  · exact fun i lo hi => gap i lo (by omega)
  exact fun i lo hi => gap i (by omega) hi

theorem seedAt (go : Launch veto h f n) (eq : f+(if b then 3 else 12) = t)
    (gap : Silent h (f+5) (t+6)) : Shows h t b := by
  intro i lo hi
  by_cases on : b
  · rw [if_pos on] at eq
    rw [Alternate.driven,if_pos on]
    exact go.begin.2 i (by omega) (by omega)
  rw [if_neg on] at eq
  rw [Alternate.driven,if_neg on]
  exact go.begin.1.rest (by omega) (by omega) gap

theorem Start.run (start : Start left right t n seed)
    (up : Harness left right L pb la ma 7 t (n+1) (t+12*n+13) n)
    (down : Harness right left R pa lb mb 13 (t+6) n (t+12*n+13) n) :
    Machine left right L R t n seed ∧ Tail left right t n := by
  constructor
  · refine ⟨?_,?_,?_,up.wire,down.wire⟩
    · intro a
      obtain ⟨f,init,eq⟩ := start.out a
      exact boot init (by omega) (up.pre a (by omega))
    · intro b
      obtain ⟨f,init,eq⟩ := start.back b
      exact boot init (by split at eq <;> omega) (down.pre b (by split at eq <;> omega))
    intro b
    obtain ⟨f,init,eq⟩ := start.back b
    exact seedAt init eq (down.pre b (by split at eq <;> omega))
  refine ⟨up.clear,down.clear,?_,?_⟩
  · rw [show t+12*n+12 = t+12*(n+1) by omega]
    exact up.extra
  rw [show t+12*n+6 = t+6+12*n by omega]
  exact down.extra

end Pinwheel.Collective.Skew
