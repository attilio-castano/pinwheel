import Pinwheel.Collective.RetryChoice

/-! A pass run of k+1 flags is a full turn through all physical phases.
Count disjoint turns, resetting the count of partial turns at each R. -/
namespace Pinwheel.Collective.Retry

open Cycle (on off)
open Feedback (Below)

def laps (k : Nat) (n : Nat) : List Bool → Nat
  | [] => n/(k+1)
  | true::w => laps k (n+1) w
  | false::w => n/(k+1) + laps k 0 w

variable {k m n q z : Nat} {u v : List Bool}

private theorem credit (h : m+z*(k+1) ≤ n) :
    m/(k+1)+z ≤ n/(k+1) := by
  have a := Nat.div_le_div_right (c := k+1) h
  rwa [Nat.mul_comm z, Nat.add_mul_div_left _ _ (by omega)] at a

theorem laps_mono (ord : Below u v) (h : m+z*(k+1) ≤ n) :
    laps k m u + z ≤ laps k n v := by
  induction u generalizing v m n z
  · obtain rfl := List.eq_nil_of_length_eq_zero ord.1.symm
    exact credit h
  rename_i a u ih
  cases v
  · have := ord.1
    simp at this
  rename_i b v
  obtain ⟨bit,tail⟩ := ord.tails
  cases a <;> cases b <;> simp only [laps]
  · have := ih (m := 0) (n := 0) (z := 0) tail (by simp)
    have := credit h
    omega
  · have use := (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mp (credit h)
    have := ih (m := 0) (n := n+1) (z := m/(k+1)+z) tail (by omega)
    omega
  · contradiction
  exact ih tail (by omega)

theorem ordered_laps (k : Nat) (ord : Below u v) : laps k 0 u ≤ laps k 0 v := by
  exact laps_mono (k := k) (z := 0) ord (by simp)

theorem before (k m n : Nat) (v : List Bool) :
    laps k m (on n ++ v) = laps k (m+n) v := by
  induction n generalizing m
  · rfl
  rename_i n ih
  rw [on,List.replicate_succ,List.cons_append,laps,show m+n.succ = m+1+n by omega]
  exact ih _

theorem extra (k m : Nat) (v : List Bool) :
    laps k (m+(k+1)) v = laps k m v+1 := by
  induction v generalizing m
  · exact Nat.add_div_right _ (by omega)
  rename_i x v ih
  cases x <;> simp only [laps]
  · rw [Nat.add_div_right _ (by omega)]
    omega
  rw [show m+(k+1)+1=m+1+(k+1) by omega,ih]

theorem lap (k : Nat) (v : List Bool) :
    laps k 0 (on (k+1) ++ v) = laps k 0 v+1 := by
  rw [before,extra]

theorem lap_bound (k m : Nat) (u : List Bool) :
    (k+1)*laps k m u ≤ m+u.length := by
  induction u generalizing m
  · exact Nat.mul_div_le _ _
  rename_i b u ih
  cases b <;> simp only [laps,List.length_cons]
  · rw [Nat.mul_add]
    have := Nat.mul_div_le m (k+1)
    have := ih 0
    omega
  have := ih (m+1)
  omega

theorem pass_run (hk : 3 ≤ k) (le : q ≤ k) (b : n ≤ k+1) :
    (q+n ≤ k ∧ run k q (on n) = q+n ∧ cost k q (on n) = n) ∨
    (k < q+n ∧ run k q (on n)+(k+1) = q+n ∧ cost k q (on n)+1 = n) := by
  induction n generalizing q
  · exact Or.inl ⟨le,rfl,rfl⟩
  rename_i n ih
  have stage : run k q (on (n+1)) = run k (move k q true) (on n) := by
    rw [on,List.replicate_succ]
    rfl
  rw [stage,show on (n+1) = true :: on n by simp [on,List.replicate_succ],cost]
  by_cases lt : q < k
  · have step : move k q true = q+1 ∧ fee k q true = 1 := by simp [move,fee]; grind
    rw [step.1,step.2]
    have := ih (q := q+1) (by omega) (by omega)
    omega
  have step : move k q true = 0 ∧ fee k q true = 0 := by simp [move,fee]; grind
  rw [step.1,step.2]
  have := ih (q := 0) (by omega) (by omega)
  omega

theorem pass_lap (hk : 3 ≤ k) (le : q ≤ k) :
    run k q (on (k+1)) = q ∧ cost k q (on (k+1)) = k := by
  have := pass_run hk le (Nat.le_refl _)
  omega

end Pinwheel.Collective.Retry
