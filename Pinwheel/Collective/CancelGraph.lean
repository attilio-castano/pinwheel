import Pinwheel.Collective.HandshakeCancel

/-! With full renewal the visible effect of a slot is deletion along a directed graph. Order of survivors is preserved. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}

def veto (d : Pair) : Offer → Bool
  | .left => d.left
  | .right => d.right
  | .silent => false

def arrow (u : Action ι) (i j : ι) := veto (u.drop j) (u.offer i)

def quiet (u : Action ι) (xs : List ι) :=
  ∀ i ∈ xs, ∀ j ∈ xs, arrow u i j = false

def keep (u : Action ι) (xs : List ι) (j : ι) := !(xs.any fun i => arrow u i j)

def stage (u : Action ι) (xs : List ι) := xs.filter (keep u xs)

def run : List (Action ι) → List ι → List ι
  | [],xs => xs
  | u::w,xs => run w (stage u xs)

def held (w : List (Action ι)) := ∀ u ∈ w, u.keep = full

def present (g : Group ι) (s : States ι) (xs : List ι) :=
  ∀ i, i ∈ xs ↔ i ∈ g ∧ free s i = true

theorem member : j ∈ stage u xs ↔ j ∈ xs ∧ ∀ i ∈ xs, arrow u i j = false := by
  simp [stage,keep]

theorem restrict (h : quiet u xs) (sub : ys ⊆ xs) : quiet u ys := by
  exact fun i a j b => h i (sub a) j (sub b)

theorem fixed (h : quiet u xs) : stage u xs = xs := by
  apply List.filter_eq_self.mpr
  intro j b
  simp [keep]
  exact fun i a => h i a j b

theorem shrinks (u : Action ι) (xs : List ι) : stage u xs ⊆ xs := by
  intro i a
  exact (member.mp a).1

theorem safe (u : Action ι) (xs : List ι) : quiet u (stage u xs) := by
  exact fun i a j b => (member.mp b).2 i (member.mp a).1

theorem inside (w : List (Action ι)) (xs : List ι) : run w xs ⊆ xs := by
  induction w generalizing xs
  · exact List.Subset.refl _
  rename_i u w ih
  exact List.Subset.trans (ih _) (shrinks u xs)

theorem stable (w : List (Action ι)) (xs : List ι) :
    ∀ u ∈ w, quiet u (run w xs) := by
  induction w generalizing xs
  · simp
  rename_i u w ih
  intro v h
  rcases List.mem_cons.mp h with rfl|m
  · exact restrict (safe v xs) (inside w _)
  exact ih _ _ m

theorem unchanged (ok : ∀ u ∈ w, quiet u xs) : run w xs = xs := by
  induction w
  · rfl
  rename_i u w ih
  rw [run,fixed (ok u (.head _))]
  exact ih (fun v h => ok v (.tail _ h))

theorem range : (∃ ys, run w ys = xs) ↔ ∀ u ∈ w, quiet u xs := by
  constructor
  · rintro ⟨ys,rfl⟩
    exact stable _ _
  exact fun h => ⟨xs,unchanged h⟩

theorem concat (w v : List (Action ι)) (xs : List ι) :
    run (w++v) xs = run v (run w xs) := by
  induction w generalizing xs
  · rfl
  rename_i u w ih
  exact ih _

end Pinwheel.Collective.Cancel
