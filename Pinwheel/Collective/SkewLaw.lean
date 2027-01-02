import Pinwheel.Collective.SkewTrain

/-! The completion law of a two-phase array with a bounded lag. -/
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

structure Tail (left : A → Chip bus) (right : B → Chip bus) (t n : Nat) : Prop where
  first : Clock left right (t+12*n+13) n
  second : Clock right left (t+12*n+13) n
  aGap : ∀ a, Silent (left a).run (t+12*n+12) (t+12*n+13)
  bGap : ∀ b, Silent (right b).run (t+12*n+6) (t+12*n+13)

structure Executes (left : A → Chip bus) (right : B → Chip bus)
    (u : Nat → A → Prop) (v : Nat → B → Prop) (t n : Nat) : Prop where
  read : ∀ j, j ≤ n → Show right (t+12*j) (v j)
  groups : ∀ j, j ≤ n → Show left (t+12*j+6) (u j)
  clear : ∀ j, j ≤ n →
    Released left (t+12*n+13+10*j) ∧ Released right (t+12*n+13+10*j)
  out : Completed left (t+12*n+13) (balance u n (n+1))
  back : Completed right (t+12*n+13) (balance (after v) n n)

theorem Machine.go (h : Machine left right L R t n (v 0)) (run : Path L R u v n)
    (tail : Tail left right t n) : Executes left right u v t n := by
  have a : ∀ i, Primed (left i).run (t+12*n+13) (balance u n (n+1) i+1) := by
    intro i
    have w := (h.blank run).next i
    rw [show t+12*(n+1) = t+12*n+12 by omega] at w
    exact w.later (by omega) (tail.aGap i)
  have b : ∀ i, Primed (right i).run (t+12*n+13) (balance (after v) n n i+1) := by
    intro i
    have w := (h.atRow run (Nat.le_refl _)).back i
    rw [show t+6+12*n = t+12*n+6 by omega] at w
    exact w.later (by omega) (tail.bGap i)
  obtain ⟨out,back⟩ := finish tail.first tail.second a b (fun _ => Nat.sub_le _ _) (fun _ => Nat.sub_le _ _)
  have clear := rounds tail.first tail.second a b (fun _ => Nat.sub_le _ _) (fun _ => Nat.sub_le _ _)
  have release (j : Nat) (le : j ≤ n) :
      Released left (t+12*n+13+10*j) ∧ Released right (t+12*n+13+10*j) := by
    obtain ⟨u,v⟩ := clear j (by omega)
    exact ⟨u.free,v.free⟩
  refine ⟨fun _ le => (h.atRow run le).seen,?_,release,out,back⟩
  intro j le
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact (h.blank run).pulse
  have row := h.atRow run le
  exact (h.out.frame (Nat.lt_succ_of_le le) row.out row.seen (run.outward j le)
    (fun i => Nat.le_trans (spent.bound _ _ i) lt)).pulse

end Pinwheel.Collective.Skew
