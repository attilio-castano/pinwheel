import Pinwheel.Collective.SubscriptionPage

/-! Size of each responsive group. A distinct set of private choices
controls which members of the group actually speak. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {g : Nat} {x y : Name}

def group (g : Nat) (y : Name) :=
  (List.finRange (seats g)).filter (fun i => alternates g i == y)

theorem in_audience (p : y ∈ reservedNames g) :
    x ∈ (group g y).map (homes g) ↔ x ∈ peers 3 y := by
  rw [group]
  constructor
  · intro m
    obtain ⟨i,q,rfl⟩ := List.mem_map.mp m
    have e : lookup 3 (reservedNames g) (homes g i) = y := beq_iff_eq.mp (List.mem_filter.mp q).2
    rcases lookup_cases (u:=3) (holes:=reservedNames g) (x:=homes g i) with b|b
    · exact ((listed i).2 ((e.symm.trans b) ▸ p)).elim
    exact e ▸ b.2
  intro m
  have q : x ∈ names (homes g) := by
    change x ∈ names (primary 3 5 4 (reservedNames g))
    rw [all_primary]
    exact (packed g).away p m
  obtain ⟨i,v,rfl⟩ := List.mem_map.mp q
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨v,beq_iff_eq.mpr ((packed g).at_one p m)⟩,rfl⟩

theorem eight (p : y ∈ reservedNames g) : (group g y).length = 8 := by
  have m : ((group g y).map (homes g)).Nodup := map_unique (f:=homes g) (List.Nodup.sublist List.filter_sublist (List.nodup_finRange (seats g)))
    (fun i _ j _ e => (book g).single.injective e)
  have a := m.length_le_of_subset (fun x e => (in_audience p).mp e)
  have b := unique_peers.length_le_of_subset (fun x e => (in_audience p).mpr e)
  have z := Nat.le_antisymm a b
  obtain ⟨t,s⟩ := (packed g).in_layer p
  rw [List.length_map,peer_count t,s] at z
  exact z

end Pinwheel.Collective.Subscription
