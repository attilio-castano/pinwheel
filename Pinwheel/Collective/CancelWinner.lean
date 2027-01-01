import Pinwheel.Collective.CancelTime

/-! Two endpoints win their first conflict against every other vertex if and only if each third member survives the corresponding triple. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

def couple (w : List (Action ι)) (xs : List ι) (x y : ι) :=
  x ∈ xs ∧ y ∈ xs ∧ x ≠ y ∧ ∀ z, Triple xs x y z → first w x y z

def same (w v : List (Action ι)) (xs : List ι) :=
  ∀ x y z, Triple xs x y z → (first w x y z ↔ first v x y z)

theorem couple.flip (a : couple w xs x y) : couple w xs y x := by
  refine ⟨a.2.1,a.1,a.2.2.1.symm,?_⟩
  intro z e
  exact (a.2.2.2 z (by unfold Triple at *; grind)).flip

theorem Small.pair (h : Small w xs) (nod : xs.Nodup) (len : 2 ≤ xs.length) :
    ∃ x y, couple w xs x y := by
  induction w
  · have := h.short nod
    omega
  rename_i u w ih
  rcases h.split with q|⟨x,y,e⟩
  · obtain ⟨x,y,a,b,ne,f⟩ := ih (h.tail (List.Subset.refl _) q)
    exact ⟨x,y,a,b,ne,fun z d => (quiet_first q a b d.2.2.1).mpr (f z d)⟩
  exact ⟨x,y,e.a,e.b,e.different,fun z d => e.forces d w⟩

theorem Small.singleton (h : Small w xs) (a : x ∈ xs) : run w [x] = [x] := by
  induction w generalizing xs
  · rfl
  rename_i u w ih
  have q : quiet u [x] := by simp [quiet,h.loop a]
  rw [run,fixed q]
  exact ih (h.tail (ys:=[x]) (by simp [a]) q) (by simp)

theorem couple.unique (e : couple w xs x y) (d : couple w xs x z) : y = z := by
  apply Classical.byContradiction
  intro ne
  have a := e.2.2.2 z ⟨e.1,e.2.1,d.2.1,e.2.2.1,d.2.2.1,ne⟩
  have b := d.2.2.2 y ⟨d.1,d.2.1,e.2.1,d.2.2.1,e.2.2.1,Ne.symm ne⟩
  exact Nat.lt_asymm a.1 b.1

theorem couple.restrict (e : couple w xs x y) (sub : ys ⊆ xs) (a : x ∈ ys) (b : y ∈ ys) :
    couple w ys x y := by
  exact ⟨a,b,e.2.2.1,fun z d => e.2.2.2 z ⟨e.1,e.2.1,sub d.2.2.1,d.2.2.2⟩⟩

theorem couple.later (e : couple (u::w) xs x y) (sub : ys ⊆ xs)
    (a : x ∈ ys) (b : y ∈ ys) (q : quiet u ys) : couple w ys x y := by
  have d := e.restrict sub a b
  exact ⟨a,b,d.2.2.1,fun z t => (quiet_first q a b t.2.2.1).mp (d.2.2.2 z t)⟩

theorem Edge.pair (e : Edge u xs i j) (w : List (Action ι)) :
    couple (u::w) xs i j := by
  exact ⟨e.a,e.b,e.different,fun z d => e.forces d w⟩

theorem Edge.apart (e : Edge u xs i j) (d : couple (u::w) xs x y) :
    Edge u xs x y ∨ (x ≠ i ∧ x ≠ j ∧ y ≠ i ∧ y ≠ j) := by
  have p := e.pair w
  by_cases a : x = i
  · subst x
    rw [d.unique p]
    exact .inl e
  by_cases b : x = j
  · subst x
    rw [d.unique p.flip]
    exact .inl e.flip
  right
  exact ⟨a,b,fun g => b (d.flip.unique (g.symm ▸ p)),fun g => a (d.flip.unique (g.symm ▸ p.flip))⟩

end Pinwheel.Collective.Cancel
