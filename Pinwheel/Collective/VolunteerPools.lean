import Pinwheel.Collective.VolunteerBounds

/-! Count edges whose source is in the augmented shadow but not enrolled.
No need to pad deficient vertices or assume regular degree. -/
namespace Pinwheel.Collective.Volunteer

open Stars Subscription

variable {u r k d a b c n m s t : Nat} {w xs ys : List Nat} {x y z : Name}
  {l : Family} {f : Name → Bool} {alt : Name → Name} {j : Int}
  {rs ts : List (Row n)} {p q : Arc}

structure Valid (w : List Nat) (u : Nat) (l : Family) (f : Name → Bool)
    (alt : Name → Name) : Prop where
  safe : Safe u l f alt
  legal : ∀ x ∈ l, f x = true → possible w (alt x)

noncomputable def pot (w : List Nat) (u k : Nat) (l : Family) (f : Name → Bool)
    (alt : Name → Name) :=
  ((layer w k).filter (spare l f alt)).flatMap (upper w u)

noncomputable def used (w : List Nat) (u k : Nat) (l : Family) :=
  ((layer w (↑k-1)).filter (lit l)).flatMap (lower w u)

def OutBound (w : List Nat) (u k d : Nat) := ∀ x ∈ layer w k, (upper w u x).length ≤ d

def InBound (w : List Nat) (u k t : Nat) := ∀ x ∈ layer w (↑k-1), t ≤ (lower w u x).length

theorem out_cost (h : OutBound w u k d) :
    (pot w u k l f alt).length ≤ d * mass w k (spare l f alt) := by
  have c (xs : Family) (z : xs ⊆ layer w k) : (xs.flatMap (upper w u)).length ≤ d * xs.length := by
    induction xs
    · simp
    rename_i x xs ih
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ e => z (List.mem_cons_of_mem _ e))) (h _ (z List.mem_cons_self))
  exact c _ (fun _ m => (List.mem_filter.mp m).1)

theorem in_cost (h : InBound w u k t) :
    t * mass w (↑k-1) (lit l) ≤ (used w u k l).length := by
  have c (xs : Family) (z : xs ⊆ layer w (↑k-1)) : t * xs.length ≤ (xs.flatMap (lower w u)).length := by
    induction xs
    · simp
    rename_i x xs ih
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (h _ (z List.mem_cons_self)) (ih (fun _ e => z (List.mem_cons_of_mem _ e)))
  exact c _ (fun _ m => (List.mem_filter.mp m).1)

theorem pot_in (a : x ∈ layer w k) (y1 : possible w y) (e : y ∈ peers u x)
    (m : reserve l f alt x = true) (p : x ∉ l) : (x,y) ∈ pot w u k l f alt := by
  apply List.mem_flatMap.mpr
  refine ⟨x,List.mem_filter.mpr ⟨a,?_⟩,List.mem_filter.mpr ⟨?_,?_⟩⟩
  · simp [spare,enrolled,p,m]
  · exact List.mem_map.mpr ⟨_,e,rfl⟩
  exact Bool.and_eq_true_iff.mpr ⟨legal_iff.mpr (mem_layer.mp a).1,legal_iff.mpr y1⟩

theorem Valid.include_bonus (h : Valid w u l f alt) (p : Inside w l) (m : Larger w u) :
    bonuses l f alt k ⊆ pot w u k l f alt := by
  rintro ⟨x,y⟩ e
  obtain ⟨a,b,c,rfl⟩ := bonus.mp e
  obtain ⟨_,t,v⟩ := peer (encloses m (p _ a)) (h.safe.near _ a c)
  exact pot_in (mem_layer.mpr ⟨h.legal _ a c,t.trans b⟩) (p _ a) v (reserved a c) (h.safe.unused a c)

end Pinwheel.Collective.Volunteer
