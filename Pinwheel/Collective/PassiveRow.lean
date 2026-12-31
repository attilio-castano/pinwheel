import Pinwheel.Collective.PairsSizes

/-! A restriction in one plan. All roles have two private bits. Choose one
representative of each pair, then leave one representative free.
A cube is a conjunction of any signed literals, including contradictions. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q t k : Nat} {a i j : Fin q} {b d : Bool}

abbrev Coins (q : Nat) := Fin q → Bool
abbrev Edge (q : Nat) := Coins q × Fin q
abbrev Row (q : Nat) := Fin q → Bool → Prop

def lift (x : Edge q) (v : Prop) : Row q :=
  fun j b => x.1 j = b ∧ (j = x.2 → v)

structure Cube (q : Nat) where
  pos : Row q
  neg : Row q

def Cube.read (c : Cube q) (z : Row q) :=
  ∀ i b, (c.pos i b → z i b) ∧ (c.neg i b → ¬z i b)

def Cube.whole (c : Cube q) (a : Fin q) := ∀ b, c.neg a b

def Cut (c : Cube q) (x : Edge q) :=
  ∃ v w : Prop, c.read (lift x v) ∧ ¬c.read (lift x w)

structure Ready (c : Cube q) (x : Edge q) : Prop where
  picks : ∀ i b, c.pos i b → x.1 i = b
  only : ∀ i, c.neg i (x.1 i) → i = x.2

def Spot (c : Cube q) (x : Edge q) :=
  c.pos x.2 (x.1 x.2) ∨ c.neg x.2 (x.1 x.2)

variable {c f : Cube q} {x y : Edge q} {v w : Prop}

theorem ready (ok : c.read (lift x v)) : Ready c x := by
  refine ⟨fun i b h => ((ok i b).1 h).1,?_⟩
  intro i no
  apply Classical.byContradiction
  intro ne
  exact (ok i _).2 no ⟨rfl,fun eq => False.elim (ne eq)⟩

theorem Cut.ready (h : Cut c x) : Ready c x := by
  obtain ⟨v,_,ok,_⟩ := h
  exact Passive.ready ok

theorem Cut.spot (h : Cut c x) : Spot c x := by
  obtain ⟨v,w,ok,miss⟩ := h
  apply Classical.byContradiction
  intro no
  apply miss
  intro i b
  constructor
  · intro yes
    obtain ⟨coin,_⟩ := (ok i b).1 yes
    refine ⟨coin,?_⟩
    intro eq
    subst i b
    exact False.elim (no (Or.inl yes))
  rintro neg ⟨coin,_⟩
  apply (ok i b).2 neg
  refine ⟨coin,?_⟩
  intro eq
  subst i b
  exact False.elim (no (Or.inr neg))

theorem Ready.whole (h : Ready c x) (full : c.whole a) : x.2 = a := by
  exact (h.only a (full _)).symm

end Pinwheel.Collective.Passive
