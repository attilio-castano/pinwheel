import Pinwheel.Collective.FlowMetersTwo

/-! A fresh B listener is required unless both counters sample B alone. -/
namespace Pinwheel.Collective.Flow.Counters

open Duplex
open Cover (yesA yesB exclusive)

variable {ι α : Type} {g : List ι} {p q : States ι} {i : ι}
    {s t : Phase} {a b : Pair} {w v : List Pair}
variable {j r : Test ι Bool} {l : List (Test ι Bool)} {k : Bool}

def BothB (j : Test ι Bool) := ∀ i, j.mask i = yesB

theorem identical {m : Test ι α} (e : ∀ i ∈ g,
    reduce (change p m a i) = reduce (change p m b i)) : Same g p [m] [a] [b] := by
  intro i t
  have k := Share.project_off (fine:=false) (e i t)
  exact ⟨e i t,congrArg (fun v : Bool => v.toNat + 0) k⟩

theorem no_B {m : Test ι α} (h : ¬sees g p m yesB) :
    Same g p [m] [yesB] [empty] := by
  apply identical
  intro i e
  have t := no_change h e
  unfold change at *
  cases x : p i <;> grind [hold,update,reduce,full,yesB,empty]

theorem hidden_B {m : Test ι α} {u : List (Test ι α)} (h : ¬sees g p m yesB) :
    Same g p (m::u) (yesB::List.replicate u.length yesB)
        (empty::List.replicate u.length yesB) := by
  cases u
  · exact no_B h
  exact missing h (by simp) (end_B _)

theorem close_B (a : Pair) (b : a.left = false) (n : Nat) :
    Closed (a :: List.replicate n yesB) := by
  cases n
  · rcases a with ⟨x,y⟩
    exact ⟨[],y,by simp [show x = false from b]⟩
  exact (end_B _).cons

theorem forced (u : Strong g p (j::l)) (e : ¬sees g p j yesB) : BothB j := by
  intro i
  apply Classical.byContradiction
  intro n
  have fail := hidden_B (u:=l) e
  have z := alone_cons.mpr ⟨yes_b,legal_B l.length⟩
  have bad : ¬alone (empty::List.replicate l.length yesB) := fun h => (alone_cons.mp h).1 rfl
  apply bad
  by_cases x : j.mask (!i) = yesB
  · refine u.extra (k:= !i) (by simp) (by simp) (close_B _ rfl _) (close_B _ rfl _) ?_ fail z
    intro y
    by_cases a : y = i
    · subst y; rw [observe,observe,omitted yes_b n]; simp
    have b : y = !i := by cases y <;> cases i <;> grind
    subst y
    rw [observe,observe,x]
    simp [meets,yesB,empty]
  refine u.basic (by simp) (by simp) ?_ fail z
  intro y
  have a : j.mask y ≠ yesB := by cases y <;> cases i <;> grind
  rw [observe,observe,omitted yes_b a]

end Pinwheel.Collective.Flow.Counters
