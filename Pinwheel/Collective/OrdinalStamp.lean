import Pinwheel.Collective.OrdinalListener

/-! One public edge, two time regions. A valid timestamp gives an ordinal
witness or the exact number of missed credits. Gaps are rejected. -/
namespace Pinwheel.Collective.Ordinal

open Classical Program.StreamingReady Pipeline
open Feedback.Drain (Fell)

variable {bus f t n j i v q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}
open Skew
open Strobe (Silent contact)
open Options (hits)
variable {z : Nat → Prop}

inductive Reply where
  | row (j : Nat)
  | short (d : Nat)
  deriving DecidableEq

def read (t n q i : Nat) : Option Reply :=
  if 1 ≤ q ∧ q ≤ n+1 then
    if i < t+12*n+5 then
      let v := i-(t+4)
      if t+4 ≤ i ∧ v%12 < 2 ∧ q ≤ v/12+1 ∧ v/12 < n then some (.row (v/12)) else none
    else
      let v := i-(t+12*n+5)
      if v%10 < 2 ∧ v/10 < q then some (.short (v/10+1)) else none
  else none

def Valid (z : Nat → Prop) (n q : Nat) : Reply → Prop
  | .row j => Found z n q j
  | .short d => hits z n < q ∧ hits z n + d = q

def Observed (h : Execution bus p) (t n q : Nat) (z : Nat → Prop) (i : Nat) :=
  Alternate.Edge h t i ∧ (i+7 ≤ t+12*n ↔ q ≤ hits z n) ∧
    ∃ a, read t n q i = some a ∧ Valid z n q a

theorem countBound (z : Nat → Prop) (j : Nat) : hits z j ≤ j := by
  induction j
  · rw [hits]; omega
  rename_i j ih
  rw [hits,Pooling.bit]
  split <;> omega

theorem publicEdge (last : Alignment.Final h t) (lo : t ≤ i) (w : Ended h i) :
    ∃ d, d < 2 ∧ Alternate.Edge h t (i+4+d) := by
  obtain ⟨d,small,edge,_⟩ := w
  refine ⟨d,small,by omega,?_,by simp [edge.2,Program.StreamingReady.Phase.busy]⟩
  intro j gt le
  exact edge.priorBusy (fun a start _ => last.quiet a (by omega)) le

theorem Listener.observe (w : Listener h t n q z) (pos : 0 < q) (fit : q ≤ n+1) :
    ∃ i, Observed h t n q z i := by
  by_cases ok : q ≤ hits z n
  · obtain ⟨j,found⟩ := reach pos ok
    obtain ⟨d,lt,edge⟩ := publicEdge w.last (by omega) (w.hit found)
    have le := countBound z j
    have bound := found.1
    have paid := found.2.2
    refine ⟨_,edge,by omega,.row j,?_,found⟩
    unfold read
    split <;> try omega
    split <;> try omega
    dsimp only
    rw [if_pos (by omega),show (t+12*j+4+d-(t+4))/12 = j by omega]
  have miss : hits z n < q := Nat.lt_of_not_ge ok
  obtain ⟨d,lt,edge⟩ := publicEdge w.last (by omega) (w.short fit miss)
  refine ⟨_,edge,by omega,.short (deficit z n q),?_,miss,by unfold deficit; omega⟩
  unfold read deficit
  split <;> try omega
  split <;> try omega
  dsimp only
  rw [if_pos (by omega)]
  congr 2
  omega

theorem Listener.stamp (w : Listener h t n q z) (pos : 0 < q) (fit : q ≤ n+1)
    (edge : Alternate.Edge h t i) : Observed h t n q z i := by
  obtain ⟨_,seen⟩ := w.observe pos fit
  rw [edge.unique seen.1]
  exact seen

theorem Listener.total (w : Listener h t n (n+1) z)
    (edge : Alternate.Edge h t i) :
    read t n (n+1) i = some (.short (n+1 - hits z n)) := by
  obtain ⟨_,_,u,seen,valid⟩ := w.stamp (by omega) (by omega) edge
  have limit := countBound z n
  cases u
  · have := Found.paid valid; omega
  rename_i d
  have eq := (show hits z n < n+1 ∧ hits z n + d = n+1 from valid).2
  rwa [show n+1-hits z n = d by omega]

end Pinwheel.Collective.Ordinal
