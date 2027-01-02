import Pinwheel.Collective.FlowReturnRetire

/-! Under renewal the public OR is exactly the set of first retirements. -/
namespace Pinwheel.Collective.Flow.Return

open Duplex

variable {ι : Type} {g : List ι} {p q : States ι} {w : List (Action ι)}
  {u v : Action ι} {i : ι} {j : Nat}

def date (g : List ι) (p : States ι) (w : List (Action ι)) (i : ι) :=
  w.length - (play g p w).detectorHits i

def newAt (g : List ι) (p : States ι) (w : List (Action ι)) (j : Nat) :=
  ∃ i ∈ g, p i = .live ∧ date g p w i = j

def used (l : List Pair) (j : Nat) := ∃ a, l[j]? = some a ∧ Sounded a

theorem Kept.busy (k : Kept w) (e : Duplex.off (p i)) :
    (play g p w).detectorHits i = w.length := by
  induction w generalizing p
  · rfl
  rename_i u w ih
  have y := k.off (g:=g) e
  simp only [play,payD,y,ih k.rest y,List.length_cons]
  simp [Nat.add_comm]

theorem Kept.bill (k : Kept (u::w)) :
    date g p (u::w) i =
      if next g u p i = .live then 1 + date g (next g u p) w i else 0 := by
  have b := (Duplex.price g (next g u p) w i).2
  unfold date
  simp only [play,payD,List.length_cons]
  split
  · rename_i e
    simp [Duplex.off,e]; omega
  rename_i e
  have t : Duplex.off (next g u p i) := by simp [Duplex.off,e]
  simp [t,k.rest.busy t,Nat.add_comm]

theorem Kept.succ (k : Kept (u::w)) :
    (∃ i ∈ g, date g p (u::w) i = j+1) ↔ newAt g (next g u p) w j := by
  unfold newAt
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  rw [k.bill]
  split <;> simp_all <;> omega

theorem Kept.later (k : Kept (u::w)) :
    newAt g p (u::w) (j+1) ↔ newAt g (next g u p) w j := by
  rw [←k.succ]
  constructor
  · rintro ⟨i,m,_,e⟩
    exact ⟨i,m,e⟩
  rintro ⟨i,m,e⟩
  refine ⟨i,m,?_,e⟩
  apply Classical.byContradiction
  intro bad
  have y : Duplex.off (p i) := by simp [Duplex.off,bad]
  unfold date at e
  simp [k.busy y] at e

theorem Kept.now (k : Kept (Return.retire u::w)) :
    newAt g p (Return.retire u::w) 0 ↔ Sounded (vote g (Return.retire u) p) := by
  rw [←retire_vote]
  unfold newAt
  simp [k.bill,Duplex.off]

theorem Kept.when (k : Kept w) (r : j < w.length) :
    newAt g p (w.map Return.retire) j ↔ used (play g p (w.map Return.retire)).words j := by
  induction w generalizing p j
  · simp at r
  rename_i u w ih
  have v := k.retire
  rw [List.map_cons] at v ⊢
  cases j
  · simp [v.now,used,play]
  rename_i j
  rw [v.later,ih k.rest (by simpa using r)]
  simp [used,play]

theorem dates (head : u.keep = Duplex.full) (k : Kept w) (o : Once w)
    (r : j < w.length) :
    (∃ i ∈ g, Signal.label g (u::w.map Return.retire) i = j+1) ↔
      used (play g (next g u initial) w).words j := by
  have y : Kept (u::w.map retire) := by
    intro a h
    rcases List.mem_cons.mp h with rfl|m
    · exact head
    exact k.retire a m
  change (∃ i ∈ g, date g initial (u::w.map retire) i = j+1) ↔ _
  rw [y.succ,k.when r,(unchanged o).1]

end Pinwheel.Collective.Flow.Return
