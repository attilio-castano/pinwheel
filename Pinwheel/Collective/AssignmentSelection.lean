import Pinwheel.Collective.AssignmentLayers

/-! A shortage objective can discard every offer after the best k. Allow arbitrary assignments from the full pool. -/
namespace Pinwheel.Collective.Assignment

variable {xs ys us vs zs : List Nat} {x y a b d k n j m : Nat}

theorem supply (p : Ordered xs) : enough j (xs.take k) = min k (enough j xs) := by
  induction xs generalizing k
  · simp [enough]
  rename_i x xs ih
  cases k
  · simp [enough]
  rename_i k
  rw [List.take_succ_cons,countHead,countHead,ih p.tail]
  by_cases h : x ≤ j
  · simp [h,Nat.succ_min_succ]
  · rw [noMore p (by omega)]
    simp [h]

theorem chosen (p : Ordered xs) (a : xs.Perm (us++zs)) (le : us.length = k) :
    enough j us ≤ enough j (xs.take k) := by
  rw [supply p]
  have b : enough j us ≤ us.length := List.countP_le_length
  unfold enough at *
  rw [a.countP_eq,List.countP_append]
  omega

theorem selectBest (p : Ordered xs) (q : Ordered ys)
    (bound : ∀ x ∈ xs, x ≤ d) (a : xs.Perm (us++zs)) (b : ys.Perm vs)
    (e : us.length = vs.length) : penalty (xs.take ys.length) ys ≤ penalty us vs := by
  have l := a.length_eq
  rw [List.length_append] at l
  have h := b.length_eq
  have c : (xs.take ys.length).length = ys.length := List.length_take_of_le (by omega)
  have r : ∀ x ∈ us, x ≤ d := fun x m => bound x (a.mem_iff.mpr (List.mem_append_left _ m))
  rw [optimalCuts p.take q c (fun x m => bound x (List.mem_of_mem_take m)),←layers r]
  apply total.order
  intro j
  have t : enough j ys = enough j vs := b.countP_eq _
  have z := chosen (j:=j) p a (e.trans h.symm)
  have m := lower (j:=j) e
  rw [need,t]
  omega

/-- One request at level two. The best unit is overqualified and the next is exact. -/
theorem excessMatters :
    penalty ([1,2].take 1) [2] = 0 ∧ distance ([1,2].take 1) [2] = 1 ∧
    distance [2] [2] = 0 := by
  decide +kernel

end Pinwheel.Collective.Assignment
