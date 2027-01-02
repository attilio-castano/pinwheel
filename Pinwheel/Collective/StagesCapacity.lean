import Pinwheel.Collective.StagesServing

/-! An accounting identity gives the optimum for every stride, phase and input length. -/
namespace Pinwheel.Collective.Stages

open Cycle

variable {k d q r i j m n : Nat} {u w : List Bool} {b : Bool} {f : Nat → Nat}

def served (k q : Nat) (w : List Bool) := w.length + act k w q - (q+k*hits k q w)

theorem capacity (valid : q < k) (w : List Bool) (n : Nat) :
    Can w k q n ↔ q + k * hits k q w + n ≤ w.length + act k w q := by
  induction w generalizing q n
  · simp only [List.length_nil,hits,Cycle.nil,Nat.zero_add,Nat.mul_zero,Nat.add_zero]
    constructor
    · rintro ⟨f,h⟩
      have := h.free
      simp at this
      by_cases pos : 0 < n
      · exact False.elim (by have := h.free 0 pos; simp at this)
      omega
    intro le
    rw [show n = 0 by omega]
    exact Can.nil _ _ _
  rename_i b w ih
  rw [List.length_cons,hits,cons,tick]
  cases q
  · cases b
    · cases n
      · have := (ih valid 0).mp (Can.nil _ _ _)
        exact iff_of_true (Can.nil _ _ _) (by simp; omega)
      rename_i n
      rw [Can.take valid,ih valid]
      simp <;> omega
    rw [Can.skip valid (Or.inr rfl),ih (show rotate k 0 < k by simp [rotate]; omega)]
    simp [rotate,Nat.mul_add] <;> omega
  rename_i q
  rw [Can.skip valid (Or.inl (by omega)),ih (show rotate k (q+1) < k by simp [rotate]; omega)]
  simp [rotate] <;> omega

theorem balance (valid : q < k) (w : List Bool) :
    q + k * hits k q w + served k q w = w.length + act k w q := by
  have := (capacity valid w 0).mp (Can.nil _ _ _)
  unfold served
  omega

theorem maximum (valid : q < k) (w : List Bool) (n : Nat) :
    Can w k q n ↔ n ≤ served k q w := by
  rw [capacity valid]
  have := balance valid w
  omega

theorem split (valid : q < k) (u w : List Bool) :
    served k q (u++w) = served k q u + served k (act k u q) w := by
  have h := balance valid (u++w)
  rw [hits_append,Cycle.append,List.length_append,Nat.mul_add] at h
  have := balance valid u
  have := balance (Cycle.closed u valid) w
  omega

theorem equalLength (pos : 0 < k) (size : w.length = k*n) :
    steps k n 0 w = served k 0 w := by
  have := balance pos w
  rw [size] at this
  have := Cycle.closed w pos
  rw [steps,Nat.mul_sub]
  have h : k*(hits k 0 w) ≤ k*n := by
    apply Nat.mul_le_mul_left
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a := k)
    rw [Nat.mul_succ]
    omega
  omega

theorem Uniform.repeatJobs (grid : Uniform k ws) (pos : 0 < k) :
    steps k ws.length 0 (wire false ws) = served k 0 (wire false ws) := by
  exact equalLength pos (grid.length false)

theorem single (w : List Bool) : served 1 0 w = w.count false := by
  have := balance (by decide : 0 < 1) w
  have := Cycle.closed w (by decide : 0 < 1)
  have := allPairs w
  omega

end Pinwheel.Collective.Stages
