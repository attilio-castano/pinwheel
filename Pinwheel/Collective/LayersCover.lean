import Pinwheel.Collective.LayersRaise

/-! Every word occurs once in the recursive family of chains. -/
namespace Pinwheel.Collective.Layers

variable {n k r i j : Nat} {b : Bool}
  {x y : Word} {A B : Family} {L : List Family}

def forest : Nat → List Family
  | 0 => [[[]]]
  | n+1 => (forest n).flatMap lift

theorem double_lift (A : Family) : (lift A).flatten.Perm (double A) := by
  cases A
  · exact List.Perm.refl _
  · rename_i x A
    simp only [lift,List.flatten_cons,List.flatten_nil,List.append_nil,double,
      List.cons_append]
    exact List.Perm.cons _ List.perm_append_comm

theorem shuffle (A B : Family) : (double A ++ double B).Perm (double (A++B)) := by
  simp only [double,List.map_append,List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

theorem doubled (L : List Family) :
    (L.flatMap lift).flatten.Perm (double L.flatten) := by
  induction L
  · exact List.Perm.refl _
  · rename_i A L ih
    rw [List.flatMap_cons,List.flatten_append,List.flatten_cons]
    exact ((double_lift A).append ih).trans (shuffle _ _)

theorem covers (n : Nat) : (forest n).flatten.Perm (cube n) := by
  induction n
  · exact List.Perm.refl _
  · rename_i n ih
    rw [forest,cube]
    exact (doubled _).trans ((ih.map (pref false)).append (ih.map (pref true)))

theorem symmetric (h : A ∈ forest n) : Ladder n A := by
  induction n generalizing A
  · simp [forest] at h
    subst A
    refine ⟨by simp,0,rfl,?_⟩
    intro j hj
    have e : j = 0 := by simpa using hj
    subst j
    rfl
  · rename_i n ih
    obtain ⟨B,hB,ha⟩ := List.mem_flatMap.mp h
    have ok := ih hB
    cases B
    · simp [lift] at ha
    · simp only [lift,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · exact long ok
      · exact short ok

end Pinwheel.Collective.Layers
