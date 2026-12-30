import Pinwheel.Collective.CrossingDialog

/-! Keep precisely edges on complete paths. A sender can transmit a core
once, independently of the requester's table. -/
namespace Pinwheel.Collective.Crossing

open Conversation
open Classical

variable {X : Type} {m n p q d : Nat} {fs : List (X → Bool)}

namespace Layers

variable {g : Layers n} {x y z : g.Offer} {i : Fin n}

theorem visit.symm (yes : g.visit x y i) : g.visit y x i := by
  induction g
  · trivial
  rename_i m g n ih; rw [visit] at yes ⊢; obtain ⟨j,a,b,c⟩ := yes; exact ⟨j,b,a,ih c⟩

theorem visit.alone (yes : g.visit x y i) : g.visit x x i := by
  induction g
  · trivial
  rename_i m g n ih; rw [visit] at yes ⊢; obtain ⟨j,_,b,c⟩ := yes; exact ⟨j,b,b,ih c⟩

theorem Le.visit (le : g.Le x z) (yes : g.visit x y i) : g.visit z y i := by
  induction g
  · trivial
  rename_i m g n ih; rw [Le] at le; rw [Layers.visit] at yes ⊢
  obtain ⟨j,a,b,c⟩ := yes; exact ⟨j,a,le.2 i j b,ih le.1 c⟩

theorem succeeds.symm (yes : g.succeeds x y) : g.succeeds y x := by
  obtain ⟨i,hit⟩ := yes; exact ⟨i,hit.symm⟩

structure Trim (g : Layers n) (x : g.Offer) (t : Set n) (z : g.Offer) : Prop where
  core : g.Tight z t
  sub : g.Le z x
  same : ∀ i, t i → ∀ y, g.visit x y i → g.visit z y i
  greatest : ∀ a s, g.Tight a s → g.Le a x → (∀ i, s i → t i) → g.Le a z

theorem reduce (x : g.Offer) (t : Set n) (active : ∀ i, t i → g.visit x x i) :
    ∃ z, g.Trim x t z := by
  induction g
  · exact ⟨(),trivial,trivial,fun _ _ _ _ => trivial,fun _ _ _ _ _ => trivial⟩
  rename_i m g n ih
  let r : Table m n := fun i j => t i ∧ x.2 i j ∧ g.visit x.1 x.1 j
  have rows : t = target r := by
    funext i; apply propext; constructor
    · intro yes; obtain ⟨j,used,_,hit⟩ := active i yes; exact ⟨j,yes,used,hit⟩
    exact fun ⟨_,hit⟩ => hit.1
  obtain ⟨prev,ok⟩ := ih x.1 (source r) (fun _ ⟨_,yes⟩ => yes.2.2)
  refine ⟨(prev,r),⟨rows,ok.core⟩,⟨ok.sub,fun _ _ hit => hit.2.1⟩,?_,?_⟩
  · intro i on y reached; obtain ⟨j,a,b,c⟩ := reached
    have use : r i j := ⟨on,b,c.alone⟩; exact ⟨j,a,use,ok.same _ ⟨i,use⟩ _ c⟩
  intro a s all sub included; rw [Tight] at all; rw [Le] at sub
  have less (i j) (e : a.2 i j) : r i j := by
    have toHere := included i (by rw [all.1]; exact ⟨j,e⟩)
    have prevOn := all.2.visits j ⟨i,e⟩
    exact ⟨toHere,sub.2 i j e,(sub.1.visit prevOn).alone⟩
  exact ⟨ok.greatest _ _ all.2 sub.1 (fun _ ⟨i,h⟩ => ⟨i,less i _ h⟩),less⟩

noncomputable def prune (g : Layers n) (x : g.Offer) :=
  Classical.choose (reduce x (g.visit x x) (fun _ h => h))

theorem pruned (x : g.Offer) : g.Trim x (g.visit x x) (g.prune x) := by
  exact Classical.choose_spec (reduce x (g.visit x x) (fun _ h => h))

theorem Core.prune (ok : g.Core x) : g.prune x = x := by
  obtain ⟨t,h⟩ := ok; have p := pruned x
  exact p.sub.anti (p.greatest _ _ h (Le.refl _) h.visits)

theorem prunedCore (x : g.Offer) : g.Core (g.prune x) := by
  exact ⟨_,(pruned x).core⟩

theorem answer (x y : g.Offer) :
    g.succeeds (g.prune x) y ↔ g.succeeds x y := by
  constructor
  · exact fun ⟨i,h⟩ => ⟨i,(pruned x).sub.visit h⟩
  exact fun ⟨i,h⟩ => ⟨i,(pruned x).same i h.alone _ h⟩

end Layers

end Pinwheel.Collective.Crossing
