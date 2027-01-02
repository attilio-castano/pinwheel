import Pinwheel.Collective.VolunteerPools

/-! For an unequal grid reuse the ambient directed-edge argument but
only on pairs in which every letter remains legal. -/
namespace Pinwheel.Collective.Volunteer

open Stars Subscription

variable {u r k d a b c n m s t : Nat} {w xs ys : List Nat} {x y z : Name}
  {l : Family} {f : Name → Bool} {alt : Name → Name} {j : Int}
  {rs ts : List (Row n)} {p q : Arc}

theorem unique_used (m : Larger w u) : (used w u k l).Nodup := by
  apply flat_unique (List.Nodup.sublist List.filter_sublist distinct)
  · exact fun _ _ => unique_forks.sublist List.filter_sublist
  rintro v a t b ⟨x,y⟩ e h
  have p := ends (encloses m (mem_layer.mp (List.mem_filter.mp a).1).1) (List.mem_filter.mp e).1
  have q := ends (encloses m (mem_layer.mp (List.mem_filter.mp b).1).1) (List.mem_filter.mp h).1
  exact p.2.2.2.1.symm.trans q.2.2.2.1

theorem used_roles (m : Larger w u) (a : Antichain l) (e : (x,y) ∈ used w u k l) :
    (x,y) ∈ pot w u k l f alt ∧ y ∉ l := by
  obtain ⟨z,p,q⟩ := List.mem_flatMap.mp e
  obtain ⟨b,c⟩ := List.mem_filter.mp p
  obtain ⟨s,t⟩ := mem_layer.mp b
  obtain ⟨d,g⟩ := List.mem_filter.mp q
  have z0 : (x,y) ∈ held u w.length k l :=
    List.mem_flatMap.mpr ⟨z,List.mem_filter.mpr ⟨mem_layer.mpr ⟨encloses m s,t⟩,c⟩,d⟩
  obtain ⟨p1,m1,m2⟩ := held_roles (f:=f) (alt:=alt) a z0
  obtain ⟨⟨_,vx⟩,w1,w2⟩ := cover.mp p1
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp g
  exact ⟨pot_in (mem_layer.mpr ⟨legal_iff.mp h1,vx⟩) (legal_iff.mp h2) w2 w1 m1,m2⟩

theorem Valid.budget (h : Valid w u l f alt) (m : Larger w u) (a : Antichain l)
    (p : Inside w l) (z : l.Nodup) (o : OutBound w u k d) (b : InBound w u k t) :
    t * mass w (↑k-1) (lit l) + (signed l f k).length ≤
      d * mass w k (spare l f alt) := by
  have y : (used w u k l ++ bonuses l f alt k).Nodup := by
    rw [List.nodup_append]
    refine ⟨unique_used m,unique_bonuses z,?_⟩
    rintro ⟨x,y⟩ e _ q rfl
    exact (used_roles (f:=f) (alt:=alt) m a e).2 (bonus.mp q).1
  have v : used w u k l ++ bonuses l f alt k ⊆ pot w u k l f alt := by
    rintro ⟨x,y⟩ e
    rcases List.mem_append.mp e with b|b
    · exact (used_roles m a b).1
    exact h.include_bonus p m b
  have j := Nat.le_trans (y.length_le_of_subset v) (out_cost o)
  rw [List.length_append,bonuses,List.length_map] at j
  exact Nat.le_trans (Nat.add_le_add_right (in_cost b) _) j

end Pinwheel.Collective.Volunteer
