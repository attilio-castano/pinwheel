import Pinwheel.Collective.PointerSwap
import Pinwheel.Collective.RoundsDigits

/-! Independent permutations followed by one unconstrained table. Every prefix query counts. -/
namespace Pinwheel.Collective.Pointer

open Rounds (fact)

variable {m n k q d b i : Nat}

def reach : List (Table q) → Fin q → Nat → Fin q
  | [], x, _ => x
  | f::_, x, 0 => f x
  | f::fs, x, i+1 => reach fs (f x) i

def count (q : Nat) : Nat → Nat
  | 0 => q^q
  | d+1 => fact q * count q d

def family (q : Nat) : (d : Nat) → Fin (count (q+1) d) → List (Table (q+1))
  | 0, x => [Compatibility.digits q (q+1) x]
  | d+1, x =>
    let c := choices (n:=count (q+1) d) (positive (q+1)) x
    permute (q+1) c.1 :: family q d c.2

theorem size (q d : Nat) : count q d = (fact q)^d*q^q := by
  induction d
  · simp [count]
  · rename_i d ih
    rw [count,ih,Nat.pow_succ',Nat.mul_assoc]

theorem length (q d : Nat) (x : Fin (count (q+1) d)) :
    (family q d x).length = d+1 := by
  induction d
  · rfl
  · rename_i d ih
    simp [family,ih]

theorem identify (q d : Nat) (x y : Fin (count (q+1) d))
    (agree : ∀ a i, i < d+1 → reach (family q d x) a i = reach (family q d y) a i) :
    x = y := by
  induction d
  · exact Compatibility.digits_injective q (q+1)
      (funext (fun a => agree a 0 (Nat.zero_lt_succ _)))
  rename_i d ih
  let take := choices (n:=count (q+1) d) (positive (q+1))
  have head : (take x).1 = (take y).1 := perm_inj _
    (funext (fun a => agree a 0 (Nat.zero_lt_succ _)))
  apply separate (n:=count (q+1) d) (positive (q+1)) head
  apply ih
  intro a i lt
  obtain ⟨j,rfl⟩ := onto _ (take x).1 a
  have eq := agree j (i+1) (Nat.succ_lt_succ lt)
  simp only [family,reach] at eq
  simp only [take] at head
  rw [←head] at eq
  exact eq

end Pinwheel.Collective.Pointer
