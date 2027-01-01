import Pinwheel.Collective.CoincidenceBroadcast

/-! Both banks see the same winning code. A product of two columns is independent of their order. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot Spans All Eligible Wired)
variable {n w m : Nat} {x y : Label} {r q : Box} {b : Banks} {bs : List Banks}
  {fs : List (Label → Bool)} {f h p v u : Label → Bool}

def meet (f h : Label → Bool) := fun x => f x && h x

def triangle : List (Label → Bool) → List (Label → Bool)
  | [] => []
  | f::fs => f :: (fs.map (meet f) ++ triangle fs)

def dim (w : Nat) := w*(w+1)/2

def freedom (fs : List (Label → Bool)) := triangle fs.dropLast

def atoms (fs : List (Label → Bool)) := (fun _ => true) :: freedom fs

theorem twice : 2*(triangle fs).length = fs.length*(fs.length+1) := by
  induction fs
  · rfl
  rename_i f fs ih
  simp only [triangle,List.length_cons,List.length_append,List.length_map]
  grind

theorem dimension : (freedom fs).length = dim (fs.length-1) := by
  have h := twice (fs:=fs.dropLast)
  rw [List.length_dropLast] at h
  rw [freedom,dim,←h]
  omega

theorem singleton (a : f ∈ fs) : f ∈ triangle fs := by
  induction fs
  · simp at a
  rename_i h fs ih
  rw [triangle,List.mem_cons,List.mem_append]
  exact (List.mem_cons.mp a).imp id (fun e => .inr (ih e))

theorem pair (a : f ∈ fs) (c : h ∈ fs) : meet f h ∈ triangle fs := by
  induction fs
  · simp at a
  rename_i p fs ih
  rw [triangle,List.mem_cons,List.mem_append]
  rcases List.mem_cons.mp a with rfl|a <;> rcases List.mem_cons.mp c with rfl|c
  · left
    funext x
    simp [meet]
  · exact .inr (.inl (List.mem_map_of_mem c))
  · have comm : meet f h = meet h f := by funext x; simp [meet,Bool.and_comm]
    rw [comm]
    exact .inr (.inl (List.mem_map_of_mem (by assumption)))
  exact .inr (.inr (ih a c))

end Pinwheel.Collective.Coincidence
