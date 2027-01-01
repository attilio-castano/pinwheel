import Pinwheel.Collective.RectangleRank

/-! A checkpoint with a deadline can only detect a union of earlier highs. -/
namespace Pinwheel.Collective.Rectangle

open Layers (cube member unique)
variable {n m k p : Nat} {x y z : Label} {ls : List (List Box)} {l : List Box}
variable {g : List Label} {r : Box} {i j : Nat}
open Listen (bits)
open Checkpoint (Test row)
variable {fs : List (Label → Bool)} {f h : Label → Bool} {vs : List Test} {v : Test}

def accepted (vs : List Test) (fs : List (Label → Bool)) (x : Label) :=
  (row vs (bits fs x)).pass

def Spans (n : Nat) (fs : List (Label → Bool)) (f : Label → Bool) :=
  ∀ x : Label, x.length = n → f x = true →
    ∃ h ∈ fs, h x = true ∧ ∀ y : Label, y.length = n → h y = true → f y = true

def All (n : Nat) (f : Label → Bool) := ∀ x : Label, x.length = n → f x = true

def Eligible (n : Nat) (fs : List (Label → Bool)) (f : Label → Bool) :=
  ∃ vs, vs.length = fs.length ∧ ∀ x : Label, x.length = n → accepted vs fs x = f x

theorem earlier (u : v.stop = false) : accepted (v::vs) (h::fs) x = true ↔
    h x = true ∧ v.test = true ∨ accepted vs fs x = true := by
  simp only [accepted,bits,List.map_cons,row,u,Bool.false_eq_true,if_false,List.headD_cons,
    List.tail_cons]
  split <;> simp_all [Checkpoint.enter]

theorem earlyColumns (e : vs.length = fs.length) :
    All n (accepted vs fs) ∨ Spans n fs.dropLast (accepted vs fs) := by
  induction vs generalizing fs
  · exact .inl fun _ _ => rfl
  rename_i v vs ih
  cases fs
  · simp at e
  rename_i h fs
  by_cases u : v.stop = true
  · exact .inr fun _ _ a => by simp [accepted,row,u] at a
  have b := Bool.eq_false_iff.mpr u
  rcases ih (Nat.succ.inj e) with a|a
  · exact .inl fun x y => (earlier b).mpr (.inr (a x y))
  apply Or.inr
  intro x y w
  have s : fs ≠ [] := by
    intro f
    subst fs
    simp at e
    subst vs
    simp [Spans,accepted,row] at a
    exact a (List.replicate n false) (by simp)
  rw [List.dropLast_cons_of_ne_nil s]
  rcases (earlier b).mp w with ⟨q,r⟩|t
  · exact ⟨h,List.mem_cons_self,q,fun _ _ v => (earlier b).mpr (.inl ⟨v,r⟩)⟩
  obtain ⟨p,z,t,r⟩ := a _ y t
  exact ⟨p,List.mem_cons_of_mem _ z,t,fun _ v w => (earlier b).mpr (.inr (r _ v w))⟩

theorem Eligible.union (b : Eligible n fs f) : All n f ∨ Spans n fs.dropLast f := by
  obtain ⟨vs,e,t⟩ := b
  rcases earlyColumns (n:=n) e with u|u
  · exact .inl fun x a => (t x a).symm.trans (u x a)
  apply Or.inr
  intro x a p
  obtain ⟨q,r,s,w⟩ := u x a ((t x a).trans p)
  exact ⟨q,r,s,fun y b v => (t y b).symm.trans (w y b v)⟩

end Pinwheel.Collective.Rectangle
