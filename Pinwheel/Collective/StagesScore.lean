import Pinwheel.Collective.StagesWire

/-! A miss saturates the answer, so either padding policy gives the same score. -/
namespace Pinwheel.Collective.Stages

open Cycle Blocks

variable {k q r i j m n : Nat} {u w : List Bool} {ws : List (List Bool)} {b : Bool}

def steps (d n q : Nat) (u : List Bool) := d*(n-hits d q u)+act d u q

theorem Uniform.receipt (grid : Uniform k ws) (b : Bool) (lo : q ≤ k) :
    (hits (width b k) q (wire b ws) = ws.length ∧
      act (width b k) (wire b ws) q = run ws q) ∨
    (b = false ∧ hits (width b k) q (wire b ws) < ws.length ∧ run ws q = k) := by
  induction ws generalizing q
  · exact Or.inl ⟨rfl,rfl⟩
  rename_i w ws ih
  have small := cap (w := w) (q := q) (by rw [grid.head]; exact lo)
  rw [grid.head] at small
  rw [run,wire_cons,hits_append,Cycle.append,List.length_cons]
  rcases Nat.lt_or_ge (advance w q) (width b k) with inside|outside
  · obtain ⟨paid,phase⟩ := pay grid.head lo inside
    rw [paid,phase,Nat.add_comm]
    rcases ih grid.tail small with ⟨e,a⟩|⟨e,a,d⟩
    · exact Or.inl ⟨congrArg Nat.succ e,a⟩
    exact Or.inr ⟨e,Nat.succ_lt_succ a,d⟩
  have bz : b = false := by cases b <;> simp [width] at * <;> omega
  subst b
  change k ≤ advance w q at outside
  have eq := Nat.le_antisymm small outside
  obtain ⟨z,a⟩ := miss grid.head lo outside
  simp only [width,Bool.toNat_false,Nat.add_zero,z,a,Nat.zero_add,eq,grid.tail.final]
  have ih0 := ih grid.tail (Nat.zero_le _)
  simp only [width,Bool.toNat_false,Nat.add_zero] at ih0
  right
  exact ⟨trivial,by omega,trivial⟩

theorem Uniform.score (grid : Uniform k ws) (b : Bool) (lo : q ≤ k) :
    min k (steps (width b k) ws.length q (wire b ws)) = run ws q := by
  unfold steps
  rcases grid.receipt b lo with ⟨e,h⟩|⟨_,lt,done⟩
  · simp [e,h,Nat.min_eq_right (grid.range lo).2]
  have := Nat.le_mul_of_pos_right (width b k) (show 0 < ws.length-hits (width b k) q (wire b ws) by omega)
  have cap : k ≤ width b k := Nat.le_add_right _ _
  omega

theorem Uniform.padded (grid : Uniform k ws) (lo : q ≤ k) :
    steps (width true k) ws.length q (wire true ws) = run ws q := by
  rcases grid.receipt true lo with ⟨e,h⟩|⟨e,_⟩
  · simp [steps,e,h]
  contradiction

def available (ws : List (List Bool)) := ws.flatten.count false

theorem allPairs (w : List Bool) :
    hits 1 0 w + w.count false = w.length := by
  induction w
  · rfl
  rename_i c w ih
  cases c <;> simp [hits,tick] <;> omega

theorem total (b : Bool) (ws : List (List Bool)) : (wire b ws).count false = available ws := by
  induction ws
  · rfl
  rename_i w ws ih
  rw [wire_cons,List.count_append,ih]
  cases b <;> simp [row,available]

theorem fast (b : Bool) (ws : List (List Bool)) :
    steps 1 (wire b ws).length 0 (wire b ws) = available ws := by
  have := allPairs (wire b ws)
  rw [total] at this
  have := Cycle.closed (wire b ws) (by decide : 0 < 1)
  rw [steps,Nat.one_mul]
  omega

end Pinwheel.Collective.Stages
