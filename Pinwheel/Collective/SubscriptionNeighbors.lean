import Pinwheel.Collective.SubscriptionForks

/-! Fill one wildcard in two different ways. Both resulting names have
one more requirement. They have precisely the original name in common. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool}

theorem fork_count (h : possible (grid u r) x) :
    (forks u x).length = spread u r (rank x).toNat := by
  induction r generalizing x
  · cases x <;> simp_all [grid,possible,forks,rank,spread]
  rename_i r ih
  rw [grid_succ] at h
  cases x
  · contradiction
  rename_i a x
  rw [possible] at h
  rw [forks,List.length_append,List.length_map,ih h.2,rank,spread,spread]
  have p := h.2.rank_bounds
  simp [grid] at p
  split
  · rw [pair_count,show r + 1 - (rank x).toNat = r - (rank x).toNat + 1 by omega,Nat.succ_mul,Nat.add_comm]
  rw [show r+1-(rank x+1).toNat = r-(rank x).toNat by omega]
  simp

theorem ends (h : possible (grid u r) z) (p : (x,y) ∈ forks u z) :
    possible (grid u r) x ∧ rank x = rank z + 1 ∧ y ∈ peers u x ∧
    face x y = z ∧ below z x ∧ below z y := by
  induction r generalizing x y z
  · cases z <;> simp_all [grid,possible,forks]
  rename_i r ih
  rw [grid_succ] at h ⊢
  cases z
  · contradiction
  rename_i c z
  rw [possible] at h
  rw [forks,List.mem_append] at p
  rcases p with m|m
  · split at m
    · obtain ⟨a,b,ax,bx,rfl,rfl⟩ := pair_member.mp m
      have q := choice.mp bx
      simp_all [possible,rank,adjacent,face,below,on_face,Stars.refl, Nat.ne_of_gt q.1]
    contradiction
  obtain ⟨⟨s,t⟩,e,g⟩ := List.mem_map.mp m
  obtain ⟨rfl,rfl⟩ := (Prod.mk.inj g).symm
  obtain ⟨m,d,b,a,c1,c2⟩ := ih h.2 e
  simp only [possible,rank,adjacent,face,below]
  grind

end Pinwheel.Collective.Subscription
