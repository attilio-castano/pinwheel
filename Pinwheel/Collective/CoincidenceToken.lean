import Pinwheel.Collective.CoincidenceLaunch

/-! One question asks whether a specified interval holds a particular nonempty word. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Eligible Spans All chunk)
open Layers (cube member)
variable {s d k n p m : Nat} {x y : Label} {ds : List Nat} {fs : List (Label → Bool)}

structure Token where
  atBit : Nat
  value : Label

variable {i j : Token} {is : List Token}

def queryBit (i : Token) (x : Label) := chunk i.atBit i.value.length x == i.value

def valid (n : Nat) (i : Token) := 0 < i.value.length ∧ i.atBit + i.value.length ≤ n

def tag (i : Token) := i.value.headD false

def word (n : Nat) (i : Token) :=
  List.replicate i.atBit (!tag i) ++ i.value ++
    List.replicate (n-(i.atBit+i.value.length)) (tag i)

def earlier (i j : Token) :=
  (i.atBit = j.atBit ∧ i.value.length = j.value.length ∧ i.value ≠ j.value) ∨
  i.atBit+i.value.length ≤ j.atBit

def tokens : Nat → List Nat → List Token
  | _,[] => []
  | s,d::ds => ((cube d).map (Token.mk s)) ++ tokens (s+d) ds

theorem population : (tokens s ds).length = (ds.map fun d => 2^d).sum := by
  induction ds generalizing s
  · rfl
  rename_i d ds ih
  simp [tokens,Rectangle.card,ih]

theorem positions (h : ∀ d ∈ ds, 0 < d) (e : i ∈ tokens s ds) :
    s ≤ i.atBit ∧ valid (s+ds.sum) i := by
  induction ds generalizing s
  · simp [tokens] at e
  rename_i d ds ih
  rw [tokens] at e
  rw [List.sum_cons,←Nat.add_assoc]
  rcases List.mem_append.mp e with u|u
  · obtain ⟨v,t,rfl⟩ := List.mem_map.mp u
    simp only [valid,member.mp t]
    exact ⟨Nat.le_refl _,h _ List.mem_cons_self,Nat.le_add_right ..⟩
  obtain ⟨a,b⟩ := ih (fun _ t => h _ (List.mem_cons_of_mem _ t)) u
  exact ⟨by omega,b⟩

theorem ordered (h : ∀ d ∈ ds, 0 < d) : (tokens s ds).Pairwise earlier := by
  induction ds generalizing s
  · exact .nil
  rename_i d ds ih
  have e : ∀ d ∈ ds, 0 < d := fun _ t => h _ (List.mem_cons_of_mem _ t)
  rw [tokens,List.pairwise_append]
  refine ⟨?_,ih e,?_⟩
  · apply List.pairwise_map.mpr
    apply (Layers.unique d).imp_of_mem
    intro x y tx ty b
    exact .inl ⟨rfl,(member.mp tx).trans (member.mp ty).symm,b⟩
  intro u v i t
  obtain ⟨x,a,rfl⟩ := List.mem_map.mp v
  exact .inr (by simp only [member.mp a]; exact (positions e t).1)

end Pinwheel.Collective.Coincidence
