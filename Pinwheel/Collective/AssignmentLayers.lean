import Pinwheel.Collective.AssignmentCut

/-! Summing across service thresholds gives the cost. Sorting attains every cut bound at once. -/
namespace Pinwheel.Collective.Assignment

variable {xs ys us vs zs : List Nat} {x y a b d k n j m : Nat}

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

def need (xs ys : List Nat) (j : Nat) := enough j ys - enough j xs

variable {f g : Nat → Nat}

theorem total.add : total (fun j => f j + g j) d = total f d + total g d := by
  induction d
  · rfl
  rename_i d ih
  rw [total,total,total,ih]
  omega

theorem total.order (h : ∀ j, f j ≤ g j) : total f d ≤ total g d := by
  induction d
  · exact Nat.le_refl _
  rename_i d ih
  exact Nat.add_le_add ih (h d)

theorem total.blank : total (fun _ => 0) d = 0 := by
  induction d <;> simp [total, *]

theorem atom : total (miss x y) d = min x d - y := by
  induction d
  · simp [total]
  rename_i d ih
  rw [total,ih,miss]
  split <;> omega

theorem layers (bound : ∀ x ∈ xs, x ≤ d) :
    total (gap xs ys) d = penalty xs ys := by
  induction xs generalizing ys
  · unfold gap penalty; simp [total.blank]
  rename_i x xs ih
  cases ys
  · unfold gap penalty; simp [total.blank]
  rename_i y ys
  have split : gap (x::xs) (y::ys) = fun j => miss x y j + gap xs ys j := funext fun _ => step
  rw [split,total.add,atom,ih (fun z h => bound z (List.mem_cons_of_mem _ h)),
    Nat.min_eq_left (bound _ List.mem_cons_self)]
  simp [penalty]

theorem optimalCuts (p : Ordered xs) (q : Ordered ys) (e : xs.length = ys.length)
    (bound : ∀ x ∈ xs, x ≤ d) : penalty xs ys = total (need xs ys) d := by
  rw [←layers bound,show gap xs ys = need xs ys from funext fun _ => tight p q e]

theorem minimizes (p : Ordered xs) (q : Ordered ys) (e : xs.length = ys.length)
    (bound : ∀ x ∈ xs, x ≤ d) (a : xs.Perm us) (b : ys.Perm vs) :
    penalty xs ys ≤ penalty us vs := by
  have le : ∀ x ∈ us, x ≤ d := fun x h => bound x (a.mem_iff.mpr h)
  have len := a.length_eq.symm.trans (e.trans b.length_eq)
  rw [optimalCuts p q e bound,←layers le]
  apply total.order
  intro j
  unfold need enough
  rw [a.countP_eq,b.countP_eq]
  exact lower len

theorem optimal (p : Ordered xs) (q : Ordered ys) (e : xs.length = ys.length)
    (sx : ∀ x ∈ xs, x ≤ d) (sy : ∀ y ∈ ys, y ≤ d) (a : xs.Perm us) (b : ys.Perm vs) :
    penalty xs ys ≤ penalty us vs ∧ penalty ys xs ≤ penalty vs us ∧
      distance xs ys ≤ distance us vs := by
  have l := minimizes p q e sx a b
  have r := minimizes q p e.symm sy b a
  exact ⟨l,r,Nat.add_le_add l r⟩

end Pinwheel.Collective.Assignment
