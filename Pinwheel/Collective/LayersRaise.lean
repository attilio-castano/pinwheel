import Pinwheel.Collective.LayersCodec

/-! One more coordinate splits each symmetric chain into a long part and a short part. -/
namespace Pinwheel.Collective.Layers

variable {n k r i j : Nat} {b : Bool}
  {x y : Word} {A B : Family} {L : List Family}

structure Ladder (n : Nat) (A : Family) : Prop where
  ordered : A.Pairwise chain
  weights : ∃ r, 2*r+A.length = n+1 ∧
    ∀ j, (p : j < A.length) → weight A[j] = r+j

def lift : Family → List Family
  | [] => []
  | x::A => [pref false x :: (x::A).map (pref true), A.map (pref false)]

theorem copies (h : A.Pairwise chain) (b : Bool) : (A.map (pref b)).Pairwise chain := by
  apply List.Pairwise.map _ _ h
  intro x y p
  simp [chain,pref,sub,count,p.1,p.2]

theorem increasing (h : (x::A).Pairwise chain) :
    (pref false x :: (x::A).map (pref true)).Pairwise chain := by
  apply List.pairwise_cons.mpr
  refine ⟨?_,copies h _⟩
  intro v mem
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  rcases List.mem_cons.mp hz with rfl|hz
  · simp [chain,pref,count,sub,refl]
  · obtain ⟨sm,lt⟩ := (List.pairwise_cons.mp h).1 z hz
    simp [chain,pref,count,sub,sm]
    omega

theorem long (h : Ladder n (x::A)) :
    Ladder (n+1) (pref false x :: (x::A).map (pref true)) := by
  obtain ⟨r,len,v⟩ := h.weights
  refine ⟨increasing h.ordered,r,?_,?_⟩
  · simp only [List.length_cons,List.length_map] at len ⊢
    omega
  intro j hj
  cases j
  · have a : weight x = r+0 := v 0 (by simp)
    simp [pref,count,a]
  · rename_i j
    rw [List.getElem_cons_succ,List.getElem_map,pref,count,v]
    simp [Nat.add_assoc]

theorem short (h : Ladder n (x::A)) : Ladder (n+1) (A.map (pref false)) := by
  obtain ⟨r,len,v⟩ := h.weights
  refine ⟨copies (List.pairwise_cons.mp h.ordered).2 _,r+1,?_,?_⟩
  · simp only [List.length_cons,List.length_map] at *
    omega
  intro j hj
  have := v (j+1) (by simpa using hj)
  rw [List.getElem_map,pref,count]
  rw [List.getElem_cons_succ] at this
  simp [this,Nat.add_assoc,Nat.add_comm 1]

theorem Ladder.mid (h : Ladder n (x::A)) :
    ∃ y ∈ x::A, middle n y := by
  obtain ⟨r,len,v⟩ := h.weights
  have p : n/2-r < (x::A).length := by simp only [List.length_cons] at len ⊢; omega
  refine ⟨(x::A)[n/2-r],List.getElem_mem _,?_⟩
  unfold middle
  rw [beq_iff_eq,v]
  simp only [List.length_cons] at len
  omega

end Pinwheel.Collective.Layers
