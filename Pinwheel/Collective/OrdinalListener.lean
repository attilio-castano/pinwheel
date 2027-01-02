import Pinwheel.Collective.OrdinalCount

/-! One disconnected guard with q credits. Contacts on real events consume
credits until the terminal event. Dummy events then reveal the deficit. -/
namespace Pinwheel.Collective.Ordinal

open Classical Program.StreamingReady Pipeline
open Feedback.Drain (Fell)

variable {bus f t n j i v q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}
open Skew
open Strobe (Silent contact)
open Options (hits)
variable {z : Nat → Prop}

structure Listener (h : Execution bus p) (t n q : Nat) (z : Nat → Prop) : Prop where
  initial : Primed h t q
  test : ∀ j, j < n → Test h (t+12*j) (z j)
  extra : Silent h (t+12*n) (t+12*n+1)
  clear : ∀ j, j ≤ n → contact h (t+12*n+1+10*j+1)
  gap : ∀ j, j < n → Silent h (t+12*n+1+10*j+7) (t+12*n+1+10*j+10)
  last : Alignment.Final h t

noncomputable def deficit (z : Nat → Prop) (n q : Nat) := q - hits z n

theorem Listener.ready (w : Listener h t n q z) (le : j ≤ n) (spare : hits z j < q) :
    Primed h (t+12*j) (q - hits z j) := by
  induction j
  · simpa only [hits,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using w.initial
  rename_i j ih
  have seen := w.test j le
  have earlier := ih (by omega) (Nat.lt_of_le_of_lt (more z (Nat.le_succ _)) spare)
  rw [hits] at spare ⊢
  have wait := earlier.wait
  let r := q - (hits z j + Pooling.bit (z j)) - 1
  have bal : q - (hits z j + Pooling.bit (z j)) = r+1 := by unfold r; omega
  rw [show q - hits z j = r+1+Pooling.bit (z j) by omega] at wait
  rw [Nat.mul_succ,←Nat.add_assoc,bal]
  refine ⟨t+12*j+10,rfl,(seen.step wait).1,?_⟩
  exact fun i lo hi => seen.gap i (by omega) hi

theorem Listener.hit (w : Listener h t n q z) (atRow : Found z n q j) :
    Ended h (t+12*j) := by
  have paid := atRow.2.2
  have ready := w.ready (j := j) (by have := atRow.1; omega) (by omega)
  rw [show q - hits z j = 1 by omega] at ready
  exact ready.endAt (w.last.later (by omega)) ((w.test j atRow.1).core atRow.2.1)

theorem Listener.short (w : Listener h t n q z) (fit : q ≤ n+1) (miss : hits z n < q) :
    Ended h (t+12*n+1+10*(deficit z n q-1)) := by
  let k := deficit z n q - 1
  have eq : q - hits z n = k+1 := by unfold k deficit; omega
  have start := (w.ready (Nat.le_refl n) miss).later (Nat.le_succ _) w.extra
  rw [eq] at start
  have all (j) (le : j ≤ k+1) : Drain h (t+12*n+1) k j := by
    induction j
    · exact ⟨fun _ => start,fun _ => by omega⟩
    rename_i j ih
    exact (ih (by omega)).next (w.last.later (by omega)) (w.clear j (by omega)) (fun _ => w.gap j (by omega))
  exact (all (k+1) (Nat.le_refl _)).done (Nat.lt_succ_self _)

end Pinwheel.Collective.Ordinal
