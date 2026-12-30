import Pinwheel.Collective.RetryPanel

/-! The total charge of a permutation is its duration times k−1
plus the number of complete turns through the spare. -/
namespace Pinwheel.Collective.Retry

open Cycle (on off)
open Feedback (Below)

def total (k : Nat) (w : List Bool) :=
  ((List.range k).map fun q => cost k q w).sum

variable {k h n : Nat} {u v : List Bool}

private theorem perm_sum {xs ys : List Nat} (p : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction p <;> simp_all only [List.sum_nil,List.sum_cons] <;> omega

private theorem add_cost (qs : List Nat) (x y : Nat → Nat) :
    (qs.map fun q => x q + y q).sum = (qs.map x).sum + (qs.map y).sum := by
  induction qs <;> simp_all only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] <;> omega

theorem total_append (p : Returns k u) (v : List Bool) :
    total k (u++v) = total k u + total k v := by
  have eq := perm_sum (p.perm.map (fun q => cost k q v))
  simp only [List.map_map,Function.comp_def] at eq
  simp only [total,sum,add_cost,eq]

private theorem constant (b : Nat) (f : Nat → Nat) (fixed : ∀ q, q < n → f q = b) :
    ((List.range n).map f).sum = n*b := by
  induction n
  · simp
  rename_i n ih
  rw [List.range_succ,List.map_append,List.sum_append,ih (fun q lt => fixed q (by omega))]
  simp [fixed,Nat.succ_mul]

theorem same_cost (fixed : ∀ q, q < k → cost k q u = h) :
    total k u = k*h := by
  exact constant h _ fixed

theorem total_false (hk : 3 ≤ k) : total k [false] = k-1 := by
  obtain ⟨n,rfl⟩ : ∃ n, k=n+1 := ⟨k-1,by omega⟩
  rw [total,List.range_succ,List.map_append,List.sum_append]
  rw [constant 1 _ (fun q lt => by simp [cost,fee,lt])]
  simp [cost,fee]

theorem total_rotation (hk : 3 ≤ k) (n : Nat) : total k (off n) = (k-1)*n := by
  induction n
  · exact (same_cost (h := 0) (fun _ _ => rfl)).trans (by simp)
  rename_i n ih
  rw [show off (n+1) = [false] ++ off n by simp [off,List.replicate_succ],
    total_append (rotates hk),total_false hk,ih,Nat.mul_succ,Nat.add_comm]

theorem total_swap (hk : 3 ≤ k) : total k (cell .swap) = (k-1)*3 := by
  rw [← total_rotation hk 3]
  exact congrArg List.sum (List.map_congr_left fun _ h => (short hk (List.mem_range.mp h) .swap).2)

theorem total_lap (hk : 3 ≤ k) :
    total k (on (k+1)) = (k-1)*(k+1)+1 := by
  rw [same_cost (h := k) (fun q h => (pass_lap hk (Nat.le_of_lt h)).2)]
  obtain ⟨n,rfl⟩ : ∃ n, k=n+1 := ⟨k-1,by omega⟩
  simp only [Nat.add_sub_cancel,Nat.succ_mul,Nat.mul_succ]
  omega

theorem budget (hk : 3 ≤ k) (a : Returns k u) :
    total k u = (k-1)*u.length + laps k 0 u := by
  generalize h : u.length = n
  induction n using Nat.strongRecOn generalizing u
  rename_i n ih
  rcases a.first hk with rfl | ⟨v,b,rfl | rfl | rfl⟩
  · rw [← h,same_cost (h := 0) (fun _ _ => rfl)]
    simp [laps]
  · have t := ih v.length (by simp at h; omega) b rfl
    rw [show false::v = [false]++v by rfl,total_append (rotates hk),total_false hk,t]
    simp only [List.length_cons] at h
    simp [laps,← h,Nat.mul_succ]
    omega
  · have t := ih v.length (by simp [cell] at h; omega) b rfl
    rw [total_append (swap_returns hk),total_swap hk,t]
    rw [List.length_append,show (cell .swap).length = 3 from rfl] at h
    have d : laps k 0 (cell .swap ++ v) = laps k 0 v := by
      change 2/(k+1)+laps k 0 v = _
      rw [Nat.div_eq_of_lt (by omega),Nat.zero_add]
    rw [d,← h,Nat.mul_add]
    omega
  have t := ih v.length (by simp [on] at h; omega) b rfl
  rw [total_append (lap_returns hk),total_lap hk,t,lap,← h,List.length_append,
    show (on (k+1)).length = k+1 by simp [on],Nat.mul_add _ _ v.length]
  omega

theorem order (hk : 3 ≤ k) (o : Below u v)
    (a : Returns k u) (b : Returns k v) : total k u ≤ total k v := by
  rw [budget hk a,budget hk b,o.1]
  exact Nat.add_le_add_left (ordered_laps k o) _

end Pinwheel.Collective.Retry
