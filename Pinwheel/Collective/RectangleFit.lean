import Pinwheel.Collective.RectangleWidth

/-! Every union of early columns can be assigned independently on a fixed winning code. -/
namespace Pinwheel.Collective.Rectangle

open Layers (cube member unique)
variable {n m k p : Nat} {x y z : Label} {ls : List (List Box)} {l : List Box}
variable {g : List Label} {r : Box} {i j : Nat}
open Listen (bits)
open Checkpoint (Test row)
variable {fs : List (Label → Bool)} {f h : Label → Bool} {vs : List Test} {v : Test}

def allows (n : Nat) (h f : Label → Bool) :=
  (cube n).all fun x => !h x || f x

def monitor (n : Nat) (fs : List (Label → Bool)) (f : Label → Bool) :=
  (fs.map fun h => Test.mk false (allows n h f) false) ++ [⟨false,false,true⟩]

theorem allowed : allows n h f = true ↔ ∀ x : Label, x.length = n → h x = true → f x = true := by
  simp [allows,List.all_eq_true,member]
  grind

theorem detects : accepted (monitor n fs f) (fs++[h]) x = true ↔
    ∃ p ∈ fs, p x = true ∧ allows n p f = true := by
  induction fs
  · simp [monitor,accepted,row]
  rename_i p fs ih
  change accepted (⟨false,allows n p f,false⟩::monitor n fs f) (p::(fs++[h])) x = true ↔ _
  rw [earlier rfl,ih]
  simp

theorem always : accepted (List.replicate fs.length ⟨false,false,false⟩) fs x = true := by
  induction fs
  · rfl
  rename_i h fs ih
  rw [List.length_cons,List.replicate_succ,earlier rfl]
  exact .inr ih

theorem language : Eligible n (fs++[h]) f ↔ All n f ∨ Spans n fs f := by
  constructor
  · intro e
    simpa using e.union
  rintro (e|e)
  · refine ⟨List.replicate _ ⟨false,false,false⟩,List.length_replicate,fun x u => ?_⟩
    exact always.trans (e x u).symm
  refine ⟨monitor n fs f,by simp [monitor],?_⟩
  intro x a
  apply Bool.eq_iff_iff.mpr
  rw [detects]
  constructor
  · rintro ⟨p,_,t,v⟩
    exact allowed.mp v x a t
  intro t
  obtain ⟨p,y,s,w⟩ := e x a t
  exact ⟨p,y,s,allowed.mpr w⟩

end Pinwheel.Collective.Rectangle
