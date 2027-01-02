import Pinwheel.Collective.SkewIndex

/-! Listener mathematics for an arbitrary event stream. Indices start at zero
and credits start at one. A hit at index j uses credit hits(z,j)+1. -/
namespace Pinwheel.Collective.Ordinal

open Classical Program.StreamingReady Pipeline
open Feedback.Drain (Fell)

variable {bus f t n j i v q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}
open Skew
open Options (hits)
variable {z : Nat → Prop}

def At (z : Nat → Prop) (q j : Nat) := z j ∧ hits z j + 1 = q

def Found (z : Nat → Prop) (n q j : Nat) := j < n ∧ At z q j

theorem more (z : Nat → Prop) (le : i ≤ j) : hits z i ≤ hits z j := by
  induction j
  · rw [show i = 0 by omega]; exact Nat.le_refl _
  rename_i j ih
  by_cases eq : i = j+1
  · rw [eq]; exact Nat.le_refl _
  exact Nat.le_trans (ih (by omega)) (by rw [hits]; omega)

theorem At.complete (on : At z q j) : hits z (j+1) = q := by
  rw [hits,Pooling.bit,if_pos on.1,on.2]

theorem Found.paid (on : Found z n q j) : q ≤ hits z n := by
  rw [← on.2.complete]
  exact more z on.1

theorem At.earliest (a : At z q j) (b : At z q i) : j ≤ i := by
  apply Nat.le_of_not_gt
  intro lt
  have le := more z (i := i+1) (j := j) lt
  rw [b.complete] at le
  have := a.2
  omega

theorem At.unique (a : At z q j) (b : At z q i) : j = i := by
  exact Nat.le_antisymm (a.earliest b) (b.earliest a)

theorem reach (pos : 0 < q) (enough : q ≤ hits z n) : ∃ j, Found z n q j := by
  induction n
  · rw [hits] at enough; omega
  rename_i n ih
  by_cases prev : q ≤ hits z n
  · obtain ⟨j,lt,on⟩ := ih prev
    exact ⟨j,by omega,on⟩
  rw [hits,Pooling.bit] at enough
  split at enough
  · exact ⟨n,by omega,by assumption,by omega⟩
  omega

end Pinwheel.Collective.Ordinal
