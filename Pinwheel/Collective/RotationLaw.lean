import Pinwheel.Collective.RotationCircuit

/-! Exact hidden-bit and round budget for one-hop OR on a cycle.
The lower bound allows all closures. Two possible sources per column suffice. -/
namespace Pinwheel.Collective.Rotation

open Concept Classical

variable {V M G : Type} {h j k n s b : Nat}
open Meeting
variable {p : Nat} {x : Subset (Fin n)} {v w : Fin n} {i : Fin s}

def Possible (n s h : Nat) :=
  ∃ u : History (Fin n) (Fin s), Solves (addr 1) u h

def Sparse (n s h : Nat) :=
  ∃ (u : History (Fin n) (Fin s)) (r : Nat → Context (Place n s) (Place n s))
    (extra : Place n s → Place n s), Solves (addr 1) u h ∧
      u 0 = start (fun _ => False) ∧ Realizes r u h ∧ ∀ j v w, r j v w → v = w ∨ v = extra w

theorem sparse (large : 3 ≤ n) (fit : n ≤ s*(h-1)) : Sparse n s h := by
  cases h
  · simp at fit; omega
  rename_i h; have pos : 0 < h := by cases h <;> simp_all <;> omega
  have b : Budget n s h := ⟨pos,fit⟩
  exact ⟨b.state,b.code,b.input,b.runs,b.init,b.realizes _,b.sparse⟩

theorem possible (large : 3 ≤ n) : Possible n s h ↔ n ≤ s*(h-1) := by
  constructor
  · rintro ⟨u,solves⟩; exact bound (circle large) solves
  intro fit; obtain ⟨u,_,_,ok,_⟩ := sparse large fit; exact ⟨u,ok⟩

theorem law (large : 3 ≤ n) : (Possible n s h ↔ Sparse n s h) ∧ (Sparse n s h ↔ n ≤ s*(h-1)) := by
  have small : Sparse n s h → n ≤ s*(h-1) := fun ⟨_,_,_,ok,_⟩ => bound (circle large) ok
  rw [possible large]; exact ⟨⟨sparse large,small⟩,small,sparse large⟩

theorem examples :
    (∀ j, ¬Possible 12 0 j) ∧ ¬Possible 12 1 12 ∧ Sparse 12 1 13 ∧
    ¬Possible 12 3 4 ∧ Sparse 12 3 5 ∧ Sparse 12 12 2 := by
  simp only [possible (by decide : 3 ≤ 12),(law (by decide : 3 ≤ 12)).2]
  simp

end Pinwheel.Collective.Rotation
