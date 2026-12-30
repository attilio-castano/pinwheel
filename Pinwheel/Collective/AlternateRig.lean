import Pinwheel.Collective.AlternateHarness

/-! Sufficient command and wiring conditions for both banks. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}
variable {A B : Type} {left : A → Chip bus} {right : B → Chip bus}
variable {x : A → Nat} {y : B → Nat}
variable {L : Layer A B} {R : Layer B A}
variable {u : Nat → A → Prop} {v : Nat → B → Prop}
variable {pa : A → Fin 3} {pb : B → Fin 3}
variable {ma da : A → Nat → Prop} {mb db : B → Nat → Prop} {seed : B → Prop}

structure Launch (left : A → Chip bus) (right : B → Chip bus)
    (t n : Nat) (seed : B → Prop) : Prop where
  out : ∀ a, ∃ f, Start (left a).run f n ∧ f+10 = t
  back : ∀ b, ∃ f, Start (right b).run f n ∧ f+(if seed b then 2 else 10) = t

theorem Launch.run (go : Launch left right t n seed)
    (up : Harness left right L pb ma da 8 t (n+1) 1 n)
    (down : Harness right left R pa mb db 12 (t+4) n 3 n) :
    Machine left right L R t n seed ∧ Tail left right t n := by
  constructor
  · refine ⟨?_,?_,up.wires,down.wires⟩
    · intro a
      obtain ⟨f,init,eq⟩ := go.out a
      exact ⟨f,init,eq,up.pre a (by omega)⟩
    intro b
    obtain ⟨f,init,eq⟩ := go.back b
    exact ⟨f,init,eq,down.pre b (by split at eq <;> omega)⟩
  have a := up.extra
  have b := down.extra
  have c := up.clear
  have d := down.clear
  rw [show t+8*(n+1) = t+8*n+8 by omega] at a c
  rw [show t+4+8*n = t+8*n+4 by omega] at b d
  exact ⟨a,b,d,c⟩

end Pinwheel.Collective.Alternate
