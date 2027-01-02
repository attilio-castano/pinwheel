import Pinwheel.Collective.SkewLayer

/-! An alternating loop with variable firing times.
The nominal phase of the clock sets
the next aperture. -/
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

structure Machine (left : A → Chip bus) (right : B → Chip bus)
    (L : Layer A B) (R : Layer B A) (t n : Nat) (seed : B → Prop) : Prop where
  first : ∀ a, Primed (left a).run t (n+1)
  second : ∀ b, Primed (right b).run (t+6) (n+1)
  seedAt : Show right t seed
  out : Wire left right L t (n+1)
  back : Wire right left R (t+6) n

structure ReadyAt (left : A → Chip bus) (right : B → Chip bus)
    (u : Nat → A → Prop) (v : Nat → B → Prop) (t n j : Nat) : Prop where
  out : Loaded left u t n j
  back : Loaded right (after v) (t+6) n j
  seen : Show right (t+12*j) (v j)

theorem Machine.begin (h : Machine left right L R t n (v 0)) :
    ReadyAt left right u v t n 0 := by
  refine ⟨fun a => ?_,fun b => ?_,h.seedAt⟩
  · simpa [balance,spent,Options.hits] using h.first a
  simpa [balance,spent,Options.hits] using h.second b

theorem Machine.step (h : Machine left right L R t n (v 0)) (run : Path L R u v n)
    (here : ReadyAt left right u v t n j) (lt : j < n) :
    ReadyAt left right u v t n (j+1) := by
  have a := h.out.frame (by omega : j < n+1) here.out here.seen (run.outward j (by omega))
    (fun i => Nat.le_trans (spent.bound _ _ i) lt)
  have pulse := a.pulse
  rw [show t+12*j+6 = t+6+12*j by omega] at pulse
  have b := h.back.frame lt here.back pulse (run.inward j lt)
    (fun i => Nat.le_trans (spent.bound _ _ i) lt)
  refine ⟨a.next,b.next,?_⟩
  rw [show t+12*(j+1) = t+6+12*j+6 by omega]
  exact b.pulse

theorem Machine.atRow (h : Machine left right L R t n (v 0)) (run : Path L R u v n)
    (le : j ≤ n) : ReadyAt left right u v t n j := by
  induction j
  · exact h.begin
  rename_i j ih
  exact h.step run (ih (by omega)) le

theorem Machine.blank (h : Machine left right L R t n (v 0)) (run : Path L R u v n) :
    Frame left u t n n := by
  have endAt := h.atRow run (Nat.le_refl _)
  exact h.out.frame (Nat.lt_succ_self n) endAt.out endAt.seen
    (run.outward n (Nat.le_refl _)) run.budget

end Pinwheel.Collective.Skew
