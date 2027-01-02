import Pinwheel.Collective.ColorsLoss

/-! Erase whole pass runs even at interior positions. The incoming
phase at the deletion site need not be on the k-state panel. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}

theorem findTurn (pos : 0 < laps k m v) :
    ∃ u z, on m ++ v = u ++ (on (k+1) ++ z) := by
  induction v generalizing m
  · have le : k+1 ≤ m := by
      apply Nat.le_of_not_lt
      intro h
      rw [laps,Nat.div_eq_of_lt (by omega)] at pos
      omega
    exact ⟨[],on (m-(k+1)),by simp [on,List.replicate_append_replicate,Nat.add_sub_of_le le]⟩
  rename_i e v ih
  cases e
  · by_cases le : k+1 ≤ m
    · refine ⟨[],on (m-(k+1)) ++ false::v,?_⟩
      rw [List.nil_append,← List.append_assoc]
      simp [on,List.replicate_append_replicate,Nat.add_sub_of_le le]
    rw [laps,Nat.div_eq_of_lt (by omega),Nat.zero_add] at pos
    obtain ⟨u,z,eq⟩ := ih pos
    change v = _ at eq
    exact ⟨on m ++ false::u,z,by rw [eq]; simp⟩
  rw [laps] at pos
  rw [show on m ++ true::v = on (m+1) ++ v by
    rw [on,on,← List.replicate_append_replicate,List.append_assoc]; rfl]
  exact ih pos

theorem stays (hk : 3 ≤ k) (le : q ≤ k) (u : List Bool) : run k q u ≤ k := by
  induction u generalizing q
  · exact le
  rename_i e u ih
  exact ih (framed hk le e).2.2

theorem unchanged (hk : 3 ≤ k) (le : q ≤ k) :
    run k q (u ++ (on (k+1) ++ v)) = run k q (u ++ v) := by
  rw [join,join,join,(pass_lap hk (stays hk le u)).1]

theorem subtractTurn (u v : List Bool) (k m : Nat) :
    laps k m (u ++ (on (k+1) ++ v)) = laps k m (u ++ v) + 1 := by
  induction u generalizing m
  · rw [List.nil_append,List.nil_append,before,extra]
  rename_i b u ih
  cases b <;> simp [laps,ih,Nat.add_assoc]

theorem universalOn (h : read w empty = on m) (x : SetOf n) :
    read w x = on m := by
  have len := congrArg List.length h
  simp [on] at len
  subst m
  apply List.map_eq_replicate_iff.mpr
  intro g hmem
  have high : g.val empty = true := List.map_eq_replicate_iff.mp h g hmem
  have both := g.property empty x
  simpa [zero_add,high] using both

theorem sameRun (hk : 3 ≤ k) :
    Returns k (u ++ (on (k+1) ++ v)) ↔ Returns k (u ++ v) := by
  constructor <;> intro h <;> constructor
  · intro i hi
    rw [← unchanged hk (Nat.le_of_lt hi)]
    exact h.inside _ hi
  · intro i j hi hj eq
    apply h.distinct _ _ hi hj
    rw [unchanged hk (Nat.le_of_lt hi),unchanged hk (Nat.le_of_lt hj),eq]
  · intro i hi
    rw [unchanged hk (Nat.le_of_lt hi)]
    exact h.inside _ hi
  intro i j hi hj eq
  rw [unchanged hk (Nat.le_of_lt hi),unchanged hk (Nat.le_of_lt hj)] at eq
  exact h.distinct _ _ hi hj eq

end Pinwheel.Collective.Colors
