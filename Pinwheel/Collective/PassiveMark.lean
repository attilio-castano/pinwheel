import Pinwheel.Collective.PassiveRow

/-! When a cube is feasible only the free representative can be
forbidden. If the free role has a positive requirement, encode that
choice by inverting its coin. Reserve one position as a default. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q t k : Nat} {a i j : Fin q} {b d : Bool}
variable {c f : Cube q} {x y : Edge q} {v w : Prop}

noncomputable def mark (c : Cube q) (a : Fin q) (x : Edge q) : Coins q :=
  fun i => if i = x.2 ∧ i ≠ a ∧ c.pos i (x.1 i) then !(x.1 i) else x.1 i

def Fits (c : Cube q) (a : Fin q) (x : Edge q) :=
  Ready c x ∧ (Spot c x ∨ x.2 = a)

theorem mark.anchor (x : Edge q) (c : Cube q) (a : Fin q) :
    mark c a x a = x.1 a := by
  simp [mark]

theorem mark.coins (u : Ready c x) (r : Ready c y) (eq : mark c a x = mark c a y) :
    x.1 = y.1 := by
  funext i
  by_cases h : ∃ b, c.pos i b
  · obtain ⟨b,pos⟩ := h
    exact (u.picks _ _ pos).trans (r.picks _ _ pos).symm
  have no (b) : ¬c.pos i b := fun yes => h ⟨b,yes⟩
  simpa only [mark,no,and_false,if_false] using congrFun eq i

theorem mark.role (u : Fits c a x) (r : Ready c y) (eq : mark c a x = mark c a y)
    (ne : x.2 ≠ a) : x.2 = y.2 := by
  have same := mark.coins u.1 r eq
  rcases u.2.resolve_right ne with on|off
  · apply Classical.byContradiction
    intro diff
    have bad := congrFun eq x.2
    simp [mark,diff,ne,←same,on] at bad
  exact r.only _ (by rw [←same]; exact off)

theorem mark.exact (u : Fits c a x) (r : Fits c a y) (eq : mark c a x = mark c a y) :
    x = y := by
  apply Prod.ext (mark.coins u.1 r.1 eq)
  by_cases i : x.2 = a
  · by_cases j : y.2 = a
    · exact i.trans j.symm
    exact (mark.role r u.1 eq.symm j).symm
  exact mark.role u r.1 eq i

end Pinwheel.Collective.Passive
