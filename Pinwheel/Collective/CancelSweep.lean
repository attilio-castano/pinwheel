import Pinwheel.Collective.CancelSolo

/-! A star of individual pair tests imposes a chain on every other program giving the same triple results. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

variable [DecidableEq ι]

def sweep (x : ι) (xs : List ι) := xs.map (single x)

theorem before (m : single x y ∈ w) (ne : x ≠ y) : time w x y < w.length := by
  induction w
  · simp at m
  rename_i u w ih
  rcases List.mem_cons.mp m with rfl|e
  · rw [at_head ne (by exact .inl ⟨rfl,rfl⟩),List.length_cons]
    omega
  rw [time,List.length_cons]
  have := ih e
  split <;> omega

theorem sweep_time (a : x ∉ ys) (b : i ≠ x) (c : j ≠ x) (w : List (Action ι)) :
    time (sweep x ys ++ w) i j = time w i j + ys.length := by
  induction ys
  · rfl
  rename_i y ys ih
  simp at a
  rw [sweep,List.map_cons,List.cons_append,no_head a.1 (by unfold names; grind)]
  rw [show List.map (single x) ys = sweep x ys from rfl,ih a.2]
  simp [Nat.add_assoc]

theorem basic.sweep (a : x ∉ xs) (m : ys ⊆ xs) : basic (x::xs) (Cancel.sweep x ys) := by
  intro u h
  obtain ⟨i,b,rfl⟩ := List.mem_map.mp h
  exact ⟨x,by simp,i,.tail _ (m b),fun d => a (d.symm ▸ m b),rfl⟩

theorem advance (nod : (x::xs).Nodup) (w : List (Action ι)) :
    xs.Pairwise (fun i j => first (sweep x xs ++ w) x i j) := by
  induction xs
  · simp
  rename_i i xs ih
  simp at nod
  rw [List.pairwise_cons]
  constructor
  · intro j b
    have xj : x ≠ j := by grind
    have ij : i ≠ j := by grind
    exact preference nod.1.1 (.inl ⟨rfl,rfl⟩) xj ij
  have rest := ih (by simp [nod])
  apply rest.imp_of_mem
  intro j k a b e
  have ne := nod.1.1
  have bump (r s : ι) (h : r ≠ i) (d : s ≠ i) :
      time (sweep x (i::xs) ++ w) r s = time (sweep x xs ++ w) r s+1 := by
    exact no_head ne (by unfold names; grind)
  have ji : j ≠ i := by grind
  have ki : k ≠ i := by grind
  rw [first,bump x j ne ji,bump x k ne ki,bump j k ji ki]
  exact ⟨Nat.succ_lt_succ e.1,Nat.succ_lt_succ e.2⟩

theorem turn (nod : (x::xs).Nodup) (yout : y ∉ xs) (zout : z ∉ xs)
    (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) (w : List (Action ι)) :
    first (sweep x xs ++ single x y::w) x y z := by
  induction xs
  · exact preference a (.inl ⟨rfl,rfl⟩) b c
  rename_i i xs ih
  simp at nod yout zout
  have key := ih (by simp [nod]) yout.2 zout.2
  have bump (r s : ι) (h : r ≠ i) (d : s ≠ i) :
      time (sweep x (i::xs) ++ single x y::w) r s =
        time (sweep x xs ++ single x y::w) r s+1 := by
    exact no_head nod.1.1 (by unfold names; grind)
  rw [first,bump x y nod.1.1 yout.1,bump x z nod.1.1 zout.1,bump y z yout.1 zout.1]
  exact ⟨Nat.succ_lt_succ key.1,Nat.succ_lt_succ key.2⟩

omit [DecidableEq ι] in
theorem height (path : (xs++[y]).Pairwise (first w x)) (endAt : first w x y z) :
    ∃ i ∈ xs++[y], time w x i + (xs.length+1) ≤ time w z y := by
  induction xs
  · exact ⟨y,by simp,by rw [comm w z y]; exact endAt.2⟩
  rename_i i xs ih
  rw [List.cons_append,List.pairwise_cons] at path
  obtain ⟨j,a,h⟩ := ih path.2
  have e := (path.1 j a).1
  exact ⟨i,.head _,by simp only [List.length_cons]; omega⟩

end Pinwheel.Collective.Cancel
