import Pinwheel.Collective.SubscriptionRelief

/-! Charge every directed edge starting from a member of the layer.
For a volunteer charge one additional edge in the opposite direction. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool} {alt : Name → Name} {j : Int}

def outgoing (u : Nat) (x : Name) := (peers u x).map (Prod.mk x)

def accounts (u : Nat) (l : Family) (k : Nat) :=
  (enrolledAt l k).flatMap (outgoing u)

def signed (l : Family) (f : Name → Bool) (k : Nat) := (enrolledAt l k).filter f

def bonuses (l : Family) (f : Name → Bool) (alt : Name → Name) (k : Nat) :=
  (signed l f k).map (fun x => (alt x,x))

def payments (u : Nat) (l : Family) (f : Name → Bool) (alt : Name → Name) (k : Nat) :=
  accounts u l k ++ bonuses l f alt k

theorem at_rank : x ∈ enrolledAt l j ↔ x ∈ l ∧ rank x = j := by
  simp [enrolledAt]

theorem account : (x,y) ∈ accounts u l k ↔ (x ∈ l ∧ rank x = k) ∧ y ∈ peers u x := by
  simp [accounts,outgoing,List.mem_flatMap,at_rank]

theorem bonus : (x,y) ∈ bonuses l f alt k ↔ y ∈ l ∧ rank y = k ∧ f y = true ∧ alt y = x := by
  simp [bonuses,signed,at_rank]
  grind

theorem unique_outgoing : (outgoing u x).Nodup := by
  exact map_unique unique_peers (fun _ _ _ _ e => (Prod.mk.inj e).2)

theorem unique_accounts (d : l.Nodup) : (accounts u l k).Nodup := by
  apply flat_unique (List.Nodup.sublist List.filter_sublist d) (fun _ _ => unique_outgoing)
  intro a _ b _ y p q
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp p
  obtain ⟨j,_,e⟩ := List.mem_map.mp q
  exact (Prod.mk.inj e).1.symm

theorem unique_bonuses (d : l.Nodup) : (bonuses l f alt k).Nodup := by
  have p : (enrolledAt l k).Nodup := d.sublist List.filter_sublist
  apply map_unique (List.Nodup.sublist List.filter_sublist p)
  intro _ _ _ _ e
  exact (Prod.mk.inj e).2

theorem Safe.distinct (h : Safe u l f alt) (d : l.Nodup) : (payments u l f alt k).Nodup := by
  rw [payments,List.nodup_append]
  refine ⟨unique_accounts d,unique_bonuses d,?_⟩
  rintro ⟨x,y⟩ m _ b rfl
  obtain ⟨p,_,q,rfl⟩ := bonus.mp b
  exact h.unused p q (account.mp m).1.1

theorem flat_degree (p : ∀ x ∈ l, possible (grid u r) x ∧ rank x = k) :
    (l.flatMap (outgoing u)).length = degree u k * l.length := by
  apply flat_size
  intro x m
  obtain ⟨a,b⟩ := p x m
  rw [outgoing,List.length_map,peer_count a,b,Int.toNat_natCast]

theorem payment_count (p : Inside (grid u r) l) :
    (payments u l f alt k).length =
    degree u k * (enrolledAt l k).length + (signed l f k).length := by
  rw [payments,List.length_append,bonuses,List.length_map,accounts]
  congr 1
  exact flat_degree (fun x e => ⟨p _ (at_rank.mp e).1,(at_rank.mp e).2⟩)

end Pinwheel.Collective.Subscription
