import Pinwheel.Collective.FlowMetersThree

/-! Without a meter two fresh listeners must still be available for the final job. -/
namespace Pinwheel.Collective.Flow.Counters

open Duplex
open Cover (yesA yesB exclusive)

variable {ι α : Type} {g : List ι} {p q : States ι} {i : ι}
    {s t : Phase} {a b : Pair} {w v : List Pair}
variable {j r : Test ι Empty} {l : List (Test ι Empty)}

theorem see_b (h : Solves g p (j::l)) : sees g p j yesB := by
  apply Classical.byContradiction
  intro n
  have f := h (w:=yesB :: List.replicate l.length yesB)
    (v:=empty :: List.replicate l.length yesB) (by simp) (by simp) (fun k => nomatch k)
    (hidden_B n) (alone_cons.mpr ⟨yes_b,legal_B _⟩)
  exact (alone_cons.mp f).1 rfl

theorem see_a (h : Solves g p [j]) (m : old g p) : sees g p j yesA := by
  apply Classical.byContradiction
  intro n
  have e : Same g p [j] [yesA] [empty] := by
    apply identical
    intro i b
    have t := no_change n b
    have z := m i b
    unfold change at *
    cases y : p i <;> grind [hold,update,reduce,yesA,empty,full]
  have f := h rfl rfl (fun k => nomatch k) e (by simp [alone,yes_a])
  exact (alone_cons.mp f).1 rfl

theorem spare (h : Solves g p [j]) : 1 ≤ (ready g (change p j yesA)).length := by
  apply free_site
  intro e
  have q : Same g p [j] [yesA] [full] := by
    apply identical
    intro i m
    have v := e i m
    unfold change at *
    cases y : p i <;> grind [off,update,reduce,full,yesA]
  have f := h rfl rfl (fun k => nomatch k) q (by simp [alone,yes_a])
  exact (alone_cons.mp f).1 rfl

theorem none (h : Solves g p (j::l)) (m : old g p) :
    (j::l).length + 1 ≤ (ready g p).length := by
  induction l generalizing j p
  · have e := decreases (see_a h m)
    have v := spare h
    simp only [List.length_cons,List.length_nil]; omega
  rename_i r l ih
  have e := decreases (see_b h)
  have v := ih (h.tail yes_b) no_early
  rw [List.length_cons]
  omega

end Pinwheel.Collective.Flow.Counters
