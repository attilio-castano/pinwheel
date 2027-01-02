import Pinwheel.Collective.ColorsDense

/-! Number the flags starting at one. Both margins read as a miss. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
variable {p h j' : Nat} {c : Bool}

def pulse (u : List Bool) : Nat → Bool
  | 0 => false
  | i+1 => u[i]?.getD false

theorem pulseUnion (w : Word n) (x y : SetOf n) (p : Nat) :
    pulse (read w (unite x y)) p = (pulse (read w x) p || pulse (read w y) p) := by
  cases p
  · rfl
  rename_i p
  simp only [pulse,read,List.getElem?_map]
  cases w[p]?
  · rfl
  rename_i g
  exact g.property _ _

theorem trailing (u : List Bool) (p : Nat) : pulse (u++[false]) p = pulse u p := by
  cases p
  · rfl
  rename_i p
  by_cases inside : p < u.length
  · simp [pulse,List.getElem?_append_left inside]
  rw [pulse,pulse,List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : u.length ≤ p)]
  cases p-u.length <;> rfl

theorem signalRun (p h : Nat) : pulse (on h) p = true ↔ 0 < p ∧ p ≤ h := by
  cases p
  · simp [pulse]
  rename_i p
  by_cases lt : p < h
  · simp [pulse,on,lt]; omega
  simp [pulse,on,lt]; omega

theorem signalCut (v : List Bool) (p h : Nat) : pulse (on h ++ false::v) p = true ↔
    0 < p ∧ p ≤ h ∨ pulse v (p-(h+1)) = true := by
  cases p
  · simp [pulse]
  rename_i p
  by_cases lt : p < h
  · rw [pulse,List.getElem?_append_left (by simpa [on] using lt : p < (on h).length)]
    simp [on,lt]; omega
  rw [pulse,List.getElem?_append_right (by simp [on]; omega)]
  simp only [on,List.length_replicate,Nat.succ_sub_succ_eq_sub]
  cases d : p-h
  · simp [pulse]; omega
  simp [pulse]; omega

def Rich (k : Nat) (u : List Bool) :=
  Packed k u ∧ 0 < laps k 0 u ∧ u.length ≠ (k+1)*laps k 0 u + 1

theorem thick (hk : 3 ≤ k) (m : Nat) : (k+1)*m = 0 ∨ 4 ≤ (k+1)*m := by
  cases m
  · exact Or.inl (Nat.mul_zero _)
  rw [Nat.mul_succ]
  omega

theorem continuity (hk : 3 ≤ k) (ok : Packed k u)
    (le : u.length ≤ (k+1)*laps k 0 u + 1 ∨ 0 < laps k 0 u)
    (prev : pulse u p = false) (yes : pulse u (p+1) = true) :
    pulse u (p+3) = true := by
  generalize size : u.length = m
  induction m using Nat.strongRecOn generalizing u p
  rename_i m ih
  rcases ok.prefix hk with all | two | ⟨a,v,eq,_,good,narrow⟩
  · have := thick hk (laps k 0 u)
    rw [Bool.eq_false_iff,ne_eq,all,signalRun] at prev
    rw [all,signalRun] at yes ⊢
    omega
  · have := thick hk (laps k 0 u)
    have len := congrArg List.length two
    simp only [on,List.length_replicate] at len
    rw [Bool.eq_false_iff,ne_eq,two,signalRun] at prev
    rw [two,signalRun] at yes ⊢
    have pos := Nat.mul_pos (by omega : 0 < k+1) (by omega : 0 < laps k 0 u)
    omega
  rw [Bool.eq_false_iff,ne_eq,eq,signalCut] at prev
  rw [eq,signalCut] at yes ⊢
  rcases yes with h | pass
  · have := thick hk a
    left; omega
  have active : (k+1)*a < p := by
    by_cases inside : p ≤ (k+1)*a
    · rw [Nat.sub_eq_zero_of_le (by omega),pulse] at pass
      contradiction
    omega
  right
  rw [eq,List.length_append,on,List.length_replicate,List.length_cons] at size
  rw [show p+1-((k+1)*a+1) = (p-((k+1)*a+1))+1 by omega] at pass
  rw [show p+3-((k+1)*a+1) = (p-((k+1)*a+1))+3 by omega]
  exact ih v.length (by omega) ⟨good,by omega⟩ (Or.inl narrow)
    (Bool.eq_false_iff.mpr fun h => prev (Or.inr h)) pass rfl

end Pinwheel.Collective.Colors
