import Pinwheel.Collective.CoincidenceWidth

/-! Share a single high for each possible reading of each block across all the banks. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot Spans chunk)
open Layers (cube member)
variable {n m k p d e s : Nat} {ds : List Nat} {x y : Label}
  {fs gs : List (Label → Bool)} {r : Box} {b : Banks} {bs : List Banks}

def basis (s d : Nat) := (cube d).map fun u x => chunk s d x == u

def symbols : Nat → List Nat → List (Label → Bool)
  | _,[] => []
  | s,d::ds => basis s d ++ symbols (s+d) ds

def Filters (n : Nat) (fs : List (Label → Bool)) (r : Box) :=
  Spans n fs r.a ∧ Spans n fs r.b

def Enough (n : Nat) (fs : List (Label → Bool)) (bs : List Banks) :=
  ∀ l ∈ interleave bs, ∀ r ∈ l, Filters n fs r

theorem numLetters : (symbols s ds).length = (ds.map fun d => 2^d).sum := by
  induction ds generalizing s
  · rfl
  rename_i d ds ih
  simp [symbols,basis,Rectangle.card,ih]

theorem permits {f : Label → Bool} (sub : basis s d ⊆ fs) (a : s+d ≤ n) :
    Spans n fs (fun x => f (chunk s d x)) := by
  intro x h t
  have c : chunk s d x ∈ cube d := by
    rw [member,chunk,List.length_take,List.length_drop]
    omega
  refine ⟨_,sub (List.mem_map_of_mem c),by simp,?_⟩
  intro y _ b
  rw [beq_iff_eq] at b
  change f (chunk s d y) = true
  rw [b]
  exact t

theorem checks (sub : basis s d ⊆ fs) (a : s+d ≤ n)
    (u : r ∈ Rectangle.group s d ∨ r ∈ no s d) : Filters n fs r := by
  rcases u with u|u
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp u
    exact ⟨permits (f:=fun x => x == v) sub a,permits (f:=dot v) sub a⟩
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp u
  exact ⟨permits (f:=fun x => x == v) sub a,permits (f:=fun y => !dot v y) sub a⟩

end Pinwheel.Collective.Coincidence
