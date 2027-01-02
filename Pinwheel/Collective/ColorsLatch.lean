import Pinwheel.Collective.ColorsReserve

/-! A fixed-price conditional substitution on three inputs using five
physical phases. Every test can ask for any local OR of requests. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m i j : Nat} {u v : List Bool} {w : Word n}

def enter := [false,true,false,false]

def leave :=
  [false,false,false,true,false,true,true,false,false,false,false]

def commit (xs : Word n) :=
  fixed n enter ++ scan 4 xs ++ fixed n leave

def outcome (b : Bool) (i : Nat) := if b && i == 0 then 1 else i

def queries (n : Nat) : Word n := (List.finRange n).map literal

theorem boundaryCost (hi : i < 3) (b : Bool) :
    run 4 i enter < 4 ∧ cost 4 i enter = 3 ∧
    run 4 (choice b (run 4 i enter)) leave = outcome b i ∧
    cost 4 (choice b (run 4 i enter)) leave = 8 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> cases b <;> decide +kernel

theorem balanced (hi : i < 3) (xs : Word n) (x : SetOf n) :
    run 4 i (read (commit xs) x) = outcome (accepted xs x) i ∧
      cost 4 i (read (commit xs) x) = 4*xs.length+11 := by
  obtain ⟨lt,p,q,r⟩ := boundaryCost hi (accepted xs x)
  obtain ⟨a,b⟩ := watched (by decide : 3 ≤ 4) lt xs x
  rw [commit,seq,seq,fixed_read,fixed_read,Retry.sum,Retry.sum,join,join,a,b,q,r,p]
  exact ⟨rfl,by omega⟩

theorem fullTest (x : SetOf n) : accepted (queries n) x = true ↔ x = full := by
  simp [accepted,queries,read,literal,List.all_eq_true]
  exact ⟨fun p => funext p,fun e i => congrFun e i⟩

open Classical in
theorem fixedPrice (hi : i < 3) (x : SetOf n) :
    (commit (queries n)).length = 5*n+15 ∧
      run 4 i (read (commit (queries n)) x) =
        (if x = full ∧ i = 0 then 1 else i) ∧
      cost 4 i (read (commit (queries n)) x) = 4*n+11 := by
  obtain ⟨a,b⟩ := balanced hi (queries n) x
  refine ⟨?_,?_,?_⟩
  · rw [commit,List.length_append,List.length_append,scanLength]
    simp [fixed,enter,leave,queries]
    omega
  · rw [a]
    simp [outcome,fullTest]
  simpa [queries] using b

end Pinwheel.Collective.Colors
