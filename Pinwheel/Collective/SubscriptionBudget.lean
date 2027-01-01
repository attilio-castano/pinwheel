import Pinwheel.Collective.SubscriptionDirected

/-! Each edge arising from a lower enrollment has neither endpoint enrolled
at this layer. Cover that edge separately from the two local charges. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool} {alt : Name → Name} {j : Int}

noncomputable def held (u r k : Nat) (l : Family) :=
  ((layer (grid u r) (↑k-1)).filter (lit l)).flatMap (forks u)

noncomputable def covered (u r k : Nat) (l : Family) (f : Name → Bool) (alt : Name → Name) :=
  ((layer (grid u r) k).filter (reserve l f alt)).flatMap (outgoing u)

theorem cover :
    (x,y) ∈ covered u r k l f alt ↔
      (possible (grid u r) x ∧ rank x = k) ∧ reserve l f alt x = true ∧ y ∈ peers u x := by
  simp [covered,List.mem_flatMap,mem_layer,outgoing]
  grind

theorem covered_count :
    (covered u r k l f alt).length =
      degree u k * mass (grid u r) k (reserve l f alt) := by
  exact flat_degree (fun _ e => mem_layer.mp (List.mem_filter.mp e).1)

theorem held_count :
    (held u r k l).length =
      spread u r k.pred * mass (grid u r) (↑k-1) (lit l) := by
  apply flat_size
  intro z e
  obtain ⟨m,h⟩ := mem_layer.mp (List.mem_filter.mp e).1
  rw [fork_count m,h,Nat.pred_eq_sub_one,show ((k : Int)-1).toNat = k-1 by omega]

theorem unique_held : (held u r k l).Nodup := by
  apply flat_unique (List.Nodup.sublist List.filter_sublist distinct) (fun _ _ => unique_forks)
  rintro a h b e ⟨i,j⟩ m p
  have t := ends (mem_layer.mp (List.mem_filter.mp h).1).1 m
  have v := ends (mem_layer.mp (List.mem_filter.mp e).1).1 p
  exact t.2.2.2.1.symm.trans v.2.2.2.1

theorem Safe.local (h : Safe u l f alt) (p : Inside (grid u r) l) :
    payments u l f alt k ⊆ covered u r k l f alt := by
  rintro ⟨x,y⟩ e
  rw [cover]
  rcases List.mem_append.mp e with m|m
  · obtain ⟨⟨a,b⟩,c⟩ := account.mp m
    exact ⟨⟨p _ a,b⟩,joined a,c⟩
  obtain ⟨a,b,c,rfl⟩ := bonus.mp m
  obtain ⟨i,j,q⟩ := peer (p _ a) (h.near _ a c)
  exact ⟨⟨i,j.trans b⟩,reserved a c,q⟩

theorem held_roles (a : Antichain l) (h : (x,y) ∈ held u r k l) :
    (x,y) ∈ covered u r k l f alt ∧ x ∉ l ∧ y ∉ l := by
  obtain ⟨z,e,g⟩ := List.mem_flatMap.mp h
  obtain ⟨b,m⟩ := List.mem_filter.mp e
  obtain ⟨i,j⟩ := mem_layer.mp b
  obtain ⟨p,q,t,_,d,c⟩ := ends i g
  have z1 := (peer p t).2.1
  have z2 := reach a _ _ m d (by omega)
  have z3 := reach a _ _ m c (by omega)
  refine ⟨cover.mpr ⟨⟨p,by omega⟩,included m d,t⟩,?_⟩
  simp [strict,enrolled] at z2 z3
  exact ⟨z2.2,z3.2⟩

theorem Safe.budget (h : Safe u l f alt) (p : Inside (grid u r) l)
    (d : l.Nodup) (a : Antichain l) (k : Nat) :
    spread u r k.pred * mass (grid u r) (↑k-1) (lit l) +
      (degree u k * (enrolledAt l k).length + (signed l f k).length) ≤
    degree u k * mass (grid u r) k (reserve l f alt) := by
  rw [←held_count,←payment_count (alt:=alt) p,←covered_count,←List.length_append]
  apply List.Nodup.length_le_of_subset
  · rw [List.nodup_append]
    refine ⟨unique_held,h.distinct d,?_⟩
    rintro ⟨x,y⟩ e _ m rfl
    have z := (held_roles (f:=f) (alt:=alt) a e).2
    rcases List.mem_append.mp m with b|b
    · exact z.1 (account.mp b).1.1
    exact z.2 (bonus.mp b).1
  rintro ⟨x,y⟩ e
  rcases List.mem_append.mp e with b|b
  · exact (held_roles a b).1
  exact h.local p b

end Pinwheel.Collective.Subscription
