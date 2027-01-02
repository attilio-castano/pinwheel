import Pinwheel.Collective.ColorsLinear

/-! With one more stored phase than logical states, an all-pass turn
can lose just one specified distinction while preserving its entire bill. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m i j : Nat} {u v : List Bool} {w : Word n}

def choice (b : Bool) (i : Nat) := if b || i != 0 then i else 2

def watch (k : Nat) (g : Flag n) : Word n := fixed n (on k) ++ [g]

def scan (k : Nat) (xs : Word n) := xs.flatMap (watch k)

def accepted (xs : Word n) (x : SetOf n) := (read xs x).all id

theorem cellChoice (hk : 3 ≤ k) (hi : i < k) (b : Bool) :
    run k i (on k ++ [b]) = choice b i ∧ cost k i (on k ++ [b]) = k := by
  have turn := pass_run (n := k) hk (Nat.le_of_lt hi) (by omega)
  rw [Retry.sum,join]
  change move k (run k i (on k)) b = _ ∧ _ + (fee k (run k i (on k)) b + 0) = k
  simp [choice,move,fee]
  grind

theorem choiceAnd (b c : Bool) (i : Nat) :
    choice c (choice b i) = choice (b && c) i := by
  cases b <;> cases c <;> simp [choice]
  grind

theorem watched (hk : 3 ≤ k) (hi : i < k) (xs : Word n) (x : SetOf n) :
    run k i (read (scan k xs) x) = choice (accepted xs x) i ∧
    cost k i (read (scan k xs) x) = k*xs.length := by
  induction xs generalizing i
  · simp [choice,scan,accepted,read,run,cost]
  rename_i g xs ih
  have eq : read (scan k (g::xs)) x = (on k ++ [g.val x]) ++ read (scan k xs) x := by
    rw [scan,List.flatMap_cons,seq,watch,seq,fixed_read]
    rfl
  obtain ⟨a,b⟩ := cellChoice hk hi (g.val x)
  obtain ⟨p,q⟩ := ih (i := choice (g.val x) i) (by simp [choice]; split <;> omega)
  rw [eq,Retry.sum,join,a,b,p,q,choiceAnd]
  simp [accepted,read,Nat.mul_add,Nat.add_comm]

theorem scanLength (k : Nat) (xs : Word n) :
    (scan k xs).length = (k+1)*xs.length := by
  induction xs
  · rfl
  rename_i g xs ih
  unfold scan at *
  rw [List.flatMap_cons,List.length_append,ih]
  simp [watch,fixed,on,Nat.mul_add,Nat.add_comm]

end Pinwheel.Collective.Colors
