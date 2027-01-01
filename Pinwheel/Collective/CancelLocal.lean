import Pinwheel.Collective.CancelGraph

/-! Tiny tests force symmetric conflicts at a slot, with at most one unordered interacting pair. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}

def correct (w : List (Action ι)) (xs : List ι) := run w xs = [] ↔ xs.length % 2 = 0

def Small (w : List (Action ι)) (xs : List ι) :=
  ∀ ys ⊆ xs, ys.Nodup → ys.length ≤ 3 → correct w ys

theorem none (w : List (Action ι)) : run w [] = [] := by
  exact List.eq_nil_of_subset_nil (inside w [])

theorem Small.restrict (h : Small w xs) (sub : ys ⊆ xs) : Small w ys := by
  exact fun z a => h z (List.Subset.trans a sub)

theorem Small.tail (h : Small (u::w) xs) (sub : ys ⊆ xs) (fixedOn : quiet u ys) :
    Small w ys := by
  intro z hz nod short
  have hit := h.restrict sub z hz nod short
  rwa [correct,run,fixed (Cancel.restrict fixedOn hz)] at hit

theorem Small.single (h : Small w xs) (a : x ∈ xs) : run w [x] ≠ [] := by
  have h₁ := h [x] (by simpa using a) (by simp) (by simp)
  simpa [correct] using h₁

theorem Small.loop (h : Small (u::w) xs) (a : x ∈ xs) : arrow u x x = false := by
  have c := h.single a
  cases e : arrow u x x
  · rfl
  simp [run,stage,keep,e,none] at c

theorem Small.opposite (h : Small (u::w) xs) (a : x ∈ xs) (b : y ∈ xs)
    (link : arrow u x y = true) : arrow u y x = true := by
  have ne : x ≠ y := by rintro rfl; rw [h.loop a] at link; contradiction
  have two := h [x,y] (by simp [a,b]) (by simp [ne]) (by simp)
  have one := h.single a
  cases e : arrow u y x
  · simp [correct,run,stage,keep,h.loop a,h.loop b,link,e] at one two
    contradiction
  rfl

theorem Small.star (h : Small (u::w) xs) (a : x ∈ xs) (b : y ∈ xs) (c : z ∈ xs)
    (xy : arrow u x y = true) (zy : arrow u z y = true) : z = x := by
  apply Classical.byContradiction
  intro ne
  have yx := h.opposite a b xy
  have yz := h.opposite c b zy
  have e := h.loop b
  have nod : [x,y,z].Nodup := by simp; grind
  have three := h [x,y,z] (by simp [a,b,c]) nod (by simp)
  simp [correct,run,stage,keep,xy,yx,yz,none] at three

theorem speaks (xy : arrow u x y = true) : u.offer x ≠ .silent := by
  intro e
  simp [arrow,e,veto] at xy

theorem Small.color (h : Small (u::w) xs) (b : y ∈ xs)
    (xy : arrow u x y = true) : u.offer x ≠ u.offer y := by
  intro eq
  have e := h.loop b
  unfold arrow at xy e
  rw [eq,e] at xy
  contradiction

theorem Small.only (h : Small (u::w) xs) (a : x ∈ xs) (b : y ∈ xs)
    (xy : arrow u x y = true) (c : z ∈ xs) :
    u.offer z ≠ .silent ↔ z = x ∨ z = y := by
  have yx := h.opposite a b xy
  have dx := speaks xy
  have dy := speaks yx
  have ne := h.color b xy
  constructor
  · intro live
    have e : u.offer z = u.offer x ∨ u.offer z = u.offer y := by
      cases h₁ : u.offer x <;> cases h₂ : u.offer y <;> cases h₃ : u.offer z <;> grind
    rcases e with e|e
    · left
      apply h.star a b c xy
      simpa [arrow,e] using (show veto (u.drop y) (u.offer x) = true from xy)
    · right
      apply h.star b a c yx
      simpa [arrow,e] using (show veto (u.drop x) (u.offer y) = true from yx)
  rintro (rfl|rfl) <;> assumption

end Pinwheel.Collective.Cancel
