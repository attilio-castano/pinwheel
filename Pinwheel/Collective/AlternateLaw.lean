import Pinwheel.Collective.AlternateTrain

/-! Data, blank and clearing form one program. The counts of
all the abstract events are available as completion times
on the individual Ready executions. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}
variable {A B : Type} {left : A → Chip bus} {right : B → Chip bus}
variable {x : A → Nat} {y : B → Nat}
variable {L : Layer A B} {R : Layer B A}
variable {u : Nat → A → Prop} {v : Nat → B → Prop}

structure Tail (left : A → Chip bus) (right : B → Chip bus) (t n : Nat) : Prop where
  outGap : ∀ a, Silent (left a).run (t+8*n+8) (t+8*n+9)
  backGap : ∀ b, Silent (right b).run (t+8*n+4) (t+8*n+7)
  first : Clock right left (t+8*n+7) n
  second : Clock left right (t+8*n+9) n

structure Executes (left : A → Chip bus) (right : B → Chip bus)
    (u : Nat → A → Prop) (v : Nat → B → Prop) (t n : Nat) : Prop where
  read : ∀ j, j ≤ n → Show right (t+8*j) (v j)
  groups : ∀ j, j ≤ n → Show left (t+8*j+4) (u j)
  early : Off right (balance (after v) n n) (t+8*n+7)
  late : Off left (balance u n (n+1)) (t+8*n+9)

theorem Machine.go (h : Machine left right L R t n (v 0)) (run : Path L R u v n)
    (tail : Tail left right t n) : Executes left right u v t n := by
  have a : ∀ i, Armed (left i).run (t+8*n+9) (balance u n (n+1) i+1) := by
    intro i
    have w := (h.blank run).next i
    rw [show t+8*(n+1) = t+8*n+8 by omega] at w
    exact w.silent (by omega) (tail.outGap i)
  have b : ∀ i, Armed (right i).run (t+8*n+7) (balance (after v) n n i+1) := by
    intro i
    have w := (h.atRow run (Nat.le_refl n)).back i
    rw [show t+4+8*n = t+8*n+4 by omega] at w
    exact w.silent (by omega) (tail.backGap i)
  obtain ⟨early,late⟩ := finish tail.first tail.second b a (h.blank run).free
    (fun _ => Nat.sub_le _ _) (fun _ => Nat.sub_le _ _)
  refine ⟨fun _ le => (h.atRow run le).seen,?_,early,late⟩
  intro j le
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact (h.blank run).pulse
  have stage := h.atRow run le
  exact (h.out.frame (Nat.lt_succ_of_le le) stage.out stage.seen (run.outward j le)
    (fun i => Nat.le_trans (spent.bound _ _ i) lt)).pulse

theorem Executes.out (e : Executes left right u v t n) (a : A) :
    Fell (left a).run (t+8*n+13+4*(n-spent u (n+1) a)) := by
  rw [show t+8*n+13+4*(n-spent u (n+1) a) =
    t+8*n+9+4*balance u n (n+1) a+4 by unfold balance; omega]
  exact (e.late a).1

theorem Executes.back (e : Executes left right u v t n) (b : B) :
    Fell (right b).run (t+8*n+11+4*(n-spent (after v) n b)) := by
  rw [show t+8*n+11+4*(n-spent (after v) n b) =
    t+8*n+7+4*balance (after v) n n b+4 by unfold balance; omega]
  exact (e.early b).1

end Pinwheel.Collective.Alternate
