import Pinwheel.Collective.HallOptimum

/-! Convex windows in deadline order satisfy the matrix criterion. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}

structure Job where
  start : Nat
  stop : Nat
  units : Nat
  proper : start ≤ stop

variable {u v : Job} {js : List Job}

def Job.bid (n : Nat) (u : Job) : Bid :=
  ⟨fun j => n ≤ j ∨ (u.start ≤ j ∧ j < u.stop), u.units⟩

def agenda (n : Nat) (js : List Job) := js.map (Job.bid n)

def Deadlines : List Job → Prop
  | [] => True
  | u::js => (∀ v ∈ js, u.stop ≤ v.stop) ∧ Deadlines js

theorem Job.tail (u : Job) (n : Nat) : Tail n 0 (u.bid n).wants := by
  exact fun _ le => iff_of_true (Or.inl le) le

theorem Job.gamma (le : u.stop ≤ v.stop) (n : Nat) :
    Gamma n (u.bid n).wants (v.bid n).wants := by
  intro j k lt fit _ ak bj
  simp only [Job.bid] at ak bj ⊢
  omega

theorem Deadlines.ordered (ok : Deadlines js) (n : Nat) :
    Ordered n (agenda n js) := by
  induction js
  · trivial
  rename_i u js ih
  obtain ⟨all,rest⟩ := ok
  refine ⟨?_,ih rest⟩
  intro p mem
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp mem
  exact Job.gamma (all v h) n

theorem Checked.maximum {bus t : Nat} {xs : List (Entry bus)}
    (checked : Checked n xs x t m g) (ordered : Ordered n (bids xs)) :
    Optimal n x (bids xs) (received xs n) ∧ Deficiency n x (bids xs) (loss n x (bids xs)) := by
  rw [checked.allocation]
  exact ordered.maximum x

end Pinwheel.Collective.Hall
