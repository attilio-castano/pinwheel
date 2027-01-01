import Pinwheel.Collective.CancelOrder

/-! A triple reveals its strict minimum edge, regardless of the order in which its members are named. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

theorem Triple.couple (d : Triple xs x y z) (f : first w x y z) :
    couple w [x,y,z] x y := by
  refine ⟨by simp,by simp,d.2.2.2.1,?_⟩
  intro i t
  have : i = z := by simp [Triple] at t; grind
  rwa [this]

theorem Small.winner (h : Small w xs) (d : Triple xs x y z) :
    run w [x,y,z] = [z] ↔ Cancel.first w x y z := by
  classical
  have g := h.restrict d.sub
  constructor
  · intro answer
    obtain ⟨i,j,c⟩ := g.pair d.nod (by simp)
    rw [g.remove c] at answer
    have mem : z ∈ trim i j [x,y,z] := inside w _ (by simp [answer])
    have key := trims.mp mem
    obtain ⟨a,b,ne,f⟩ := c
    simp at a b
    obtain ⟨_,_,_,xy,xz,yz⟩ := d
    have pair : i = x ∧ j = y ∨ i = y ∧ j = x := by grind
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact f z ⟨by simp,by simp,by simp,xy,xz,yz⟩
    exact (f z ⟨by simp,by simp,by simp,xy.symm,yz,xz⟩).flip
  intro e
  rw [g.remove (d.couple e)]
  have eq : trim x y [x,y,z] = [z] := by
    obtain ⟨_,_,_,xy,xz,yz⟩ := d
    simp [trim,xy.symm,xz.symm,yz.symm]
  rw [eq,h.singleton d.2.2.1]

theorem interface (h : Small w xs) (g : Small v xs) :
    same w v xs ↔ ∀ ys ⊆ xs, ys.Nodup → run w ys = run v ys := by
  constructor
  · intro e ys sub
    exact (e.sub sub).result (h.restrict sub) (g.restrict sub)
  intro r i j k t
  rw [←h.winner t,←g.winner t,r _ t.sub t.nod]

theorem choice (h : Small w xs) (d : Triple xs x y z) :
    first w x y z ∨ first w y z x ∨ first w z x y := by
  obtain ⟨i,j,a,b,ne,f⟩ := (h.restrict d.sub).pair d.nod (by simp)
  have e (k : ι) (m : k ∈ [x,y,z]) (left : i ≠ k) (right : j ≠ k) :=
    f k ⟨a,b,m,ne,left,right⟩
  obtain ⟨_,_,_,xy,xz,yz⟩ := d
  simp at a b
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> try contradiction
  all_goals first
    | exact .inl (e _ (by simp) (by assumption) (by assumption))
    | exact .inl (e _ (by simp) (by assumption) (by assumption)).flip
    | exact .inr (.inl (e _ (by simp) (by grind) (by grind)))
    | exact .inr (.inl (e _ (by simp) (by grind) (by grind)).flip)
    | exact .inr (.inr (e _ (by simp) (by grind) (by grind)))
    | exact .inr (.inr (e _ (by simp) (by grind) (by grind)).flip)

end Pinwheel.Collective.Cancel
