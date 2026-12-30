import Pinwheel.Collective.AlternateFrame

/-! Alternating two updates every eight clocks.
Exhibit a trace satisfying the two abstract equations.
The physical executions must then give those very outputs. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i v q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}
variable {A B : Type} {left : A → Chip bus} {right : B → Chip bus}
variable {x : A → Nat} {y : B → Nat}
variable {L : Layer A B} {R : Layer B A}

variable {u : Nat → A → Prop} {v : Nat → B → Prop}

def after (v : Nat → B → Prop) (j : Nat) := v (j+1)

structure Path (L : Layer A B) (R : Layer B A)
    (u : Nat → A → Prop) (v : Nat → B → Prop) (n : Nat) : Prop where
  outward : ∀ j, j ≤ n → u j = L.fire j (v j)
  inward : ∀ j, j < n → v (j+1) = R.fire j (u j)
  budget : ∀ a, spent u (n+1) a ≤ n

structure Machine (left : A → Chip bus) (right : B → Chip bus)
    (L : Layer A B) (R : Layer B A) (t n : Nat) (seed : B → Prop) : Prop where
  first : ∀ a, Begin (left a).run t n
  second : ∀ b, Seed (right b).run t n (seed b)
  out : Wire left right L t (n+1)
  back : Wire right left R (t+4) n

structure ReadyAt (left : A → Chip bus) (right : B → Chip bus)
    (u : Nat → A → Prop) (v : Nat → B → Prop) (t n j : Nat) : Prop where
  out : Loaded left u t n j
  back : Loaded right (after v) (t+4) n j
  seen : Show right (t+8*j) (v j)

theorem Machine.begin (h : Machine left right L R t n (v 0)) :
    ReadyAt left right u v t n 0 := by
  refine ⟨fun a => ?_,fun b => ?_,fun b => ((h.second b).run).2⟩
  · simpa [balance,spent,Options.hits] using (h.first a).run
  simpa [balance,spent,Options.hits] using ((h.second b).run).1

theorem Machine.step (h : Machine left right L R t n (v 0)) (run : Path L R u v n)
    (here : ReadyAt left right u v t n j) (lt : j < n) :
    ReadyAt left right u v t n (j+1) := by
  have a := h.out.frame (by omega : j < n+1) here.out here.seen (run.outward j (by omega))
    (fun i => Nat.le_trans (spent.bound _ _ i) lt)
  have pulse := a.pulse
  rw [show t+8*j+4 = t+4+8*j by omega] at pulse
  have b := h.back.frame lt here.back pulse (run.inward j lt)
    (fun i => Nat.le_trans (spent.bound _ _ i) lt)
  refine ⟨a.next,b.next,?_⟩
  rw [show t+8*(j+1) = t+4+8*j+4 by omega]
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

end Pinwheel.Collective.Alternate
