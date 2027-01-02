import Pinwheel.Collective.ColorsMaxima

/-! A two-valued charge is always a test for two of three masks.
If there is no triangle of cheap offers, two masks suffice. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}

def majority (a b c : Bool) := (a && b) || (a && c) || (b && c)

def Three (F : SetOf n → Bool) :=
  ∃ a b c, ∀ x, F x = majority (outside a x) (outside b x) (outside c x)

theorem ThreeLosses.loss (hk : 3 ≤ k) (inc : Increasing F) (h : Separates k F w)
    (t : ThreeLosses F i j l) (x : SetOf n) : F x = false ↔ sub x i ∨ sub x j ∨ sub x l := by
  constructor
  · intro loss
    obtain ⟨s,p,q⟩ := Five.maximal loss
    rcases t.all hk h q with rfl | rfl | rfl
    · exact Or.inl p
    · exact Or.inr (Or.inl p)
    exact Or.inr (Or.inr p)
  rintro (p | p | p)
  · exact Five.below inc p t.a.1
  · exact Five.below inc p t.b.1
  exact Five.below inc p t.c.1

theorem precisely (a b c : Bool) : majority a b c = false ↔
    (a = false ∧ b = false) ∨ (a = false ∧ c = false) ∨ (b = false ∧ c = false) := by
  cases a <;> cases b <;> cases c <;> decide

theorem ThreeLosses.rule (hk : 3 ≤ k) (inc : Increasing F) (h : Separates k F w)
    (t : ThreeLosses F i j l) : Three F := by
  refine ⟨unite i j,unite i l,unite j l,fun x => ?_⟩
  have test : F x = false ↔ majority (outside (unite i j) x)
      (outside (unite i l) x) (outside (unite j l) x) = false := by
    rw [t.loss hk inc h,precisely,disjoint hk inc h t.a t.b t.c t.bc,
      disjoint hk inc h t.b t.a t.c t.ac,disjoint hk inc h t.c t.a t.b t.ab,
      unites j i,unites l i,unites l j]
    simp only [Five.subset]
  exact Bool.eq_iff_iff.mpr (by grind)

theorem twoOrThree (hk : 3 ≤ k) (hd : 0 < d)
    (lo : F empty = false) (hi : F full = true) (p : Premium k d F) :
    Two F ∨ Three F ∧ Triangle F := by
  have inc := p.increasing hd
  by_cases bad : Triangle F
  · obtain ⟨i,j,l,t⟩ := threeLosses inc bad
    obtain ⟨w,h,_⟩ := p.block hk hd lo hi
    exact Or.inr ⟨t.rule hk inc h,bad⟩
  exact Or.inl (Five.twoMasks inc lo bad)

end Pinwheel.Collective.Colors
