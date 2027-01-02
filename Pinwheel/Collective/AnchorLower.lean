import Pinwheel.Collective.AnchorTest

/-! Ordered block costs follow from nested challenges even if every pair's loss date can vary. -/
namespace Pinwheel.Collective.Anchor

open Inhibit Alphabet
open Radix (Live value)

variable {ι : Type} {g h : Group ι} {s r : States ι} {a b : ι}
  {u : Command ι} {xs : List (Command ι)} {k n : Nat}
  {v : Nat} {f : Fin (2^v) → ι}

structure Roles (ι : Type) (width : Nat → Nat) where
  fixed : Nat → ι
  other : (i : Nat) → Fin (2^width i) → ι

variable {width : Nat → Nat} {p : Roles ι width}

inductive Past (p : Roles ι width) : Nat → Group ι → Prop
  | first : Past p 0 []
  | more {i : Nat} {g : Group ι} (h : Past p i g) (x : Fin (2^width i)) :
      Past p (i+1) (p.other i x :: p.fixed i :: g)

def Works (p : Roles ι width) (xs : List (Command ι)) (n : Nat) :=
  ∀ i, i < n → ∀ g, Past p i g → Test xs g (p.fixed i) (p.other i)

theorem start (width : Nat → Nat) : used width 1 = 2^width 0 := by
  have h := least (Nat.two_pow_pos (width 0)) (Nat.le_refl 0) (Nat.dvd_zero _)
  rw [used,used,Nat.eq_zero_of_le_zero h,Nat.zero_add]

theorem choose (ok : Works p xs n) (le : k+1 ≤ n) :
    ∃ g, Past p (k+1) g ∧ Survives g xs ∧ used width (k+1) ≤ seen g Inhibit.initial xs + 1 := by
  induction k
  · have a := ok 0 le [] .first
    obtain ⟨j,h⟩ := initial a.distinct
    exact ⟨_,.more .first j,a.has j,(start width).symm ▸ h⟩
  rename_i k ih
  obtain ⟨g,arrive,live,h⟩ := ih (by omega)
  have a := ok (k+1) le g arrive
  obtain ⟨j,larger⟩ := a.pick live
  exact ⟨_,.more arrive j,a.has j,Nat.le_trans (carry _ h) larger⟩

theorem lower (ok : Works p xs n) : used width n ≤ 2^xs.length := by
  cases n
  · exact Nat.zero_le _
  · obtain ⟨g,_,_,h⟩ := choose ok (Nat.le_refl _)
    exact Nat.le_trans h (seen_lt _ _ _)

end Pinwheel.Collective.Anchor
