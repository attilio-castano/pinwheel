import Pinwheel.Collective.AdmitGreedy
import Pinwheel.Collective.InhibitClear

/-! Only a parity answer on two requests is needed to query any one edge. -/
namespace Pinwheel.Collective.Admit

open Inhibit

variable {i j k m n t b : Nat} {e : Graph} {r : Request}
  {g : Group Nat} {h : List Nat} {s : States Nat}

def both (i j : Nat) : Request := fun k => k == i || k == j

def parity (e : Graph) (r : Request) (n : Nat) := (greedy e r n).length % 2 == 1

theorem skip (e : Graph) (le : m ≤ n) (quiet : ∀ i, m ≤ i → i < n → r i = false) :
    greedy e r n = greedy e r m := by
  induction le
  · rfl
  · rename_i k lo ih
    rw [greedy]
    simp [admit,quiet k lo (by omega),add,ih (fun i a b => quiet i a (by omega))]

theorem pair_first (e : Graph) (lt : i < j) : greedy e (both i j) j = [i] := by
  rw [skip e lt (by intro k a b; simp [both]; omega), greedy]
  rw [skip e (Nat.zero_le i) (by intro k a b; simp [both]; omega)]
  simp [both,greedy,add,admit,blocked]

theorem query (e : Graph) (lt : i < j) (bound : j < n) :
    parity e (both i j) n = e j i := by
  unfold parity
  rw [skip e bound (by intro k a b; simp [both]; omega),greedy,pair_first e lt]
  cases h : e j i <;> simp [both,add,admit,blocked,conflict,h,lt]

end Pinwheel.Collective.Admit
