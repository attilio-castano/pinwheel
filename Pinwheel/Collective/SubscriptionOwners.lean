import Pinwheel.Collective.SubscriptionRegister

/-! Give identities to the available names, and a backup to each owner
at distance one from any reserved name. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool}
  {rs : List (Row n)} {o : Row n} {v i j : Fin n}
  {mask : Option (List Bool)} {bs : List Bool} {home backup showAt : Fin n → Name} {onAir : Fin n → Bool} {holes : Family}

def primary (u r k : Nat) (holes : Family) := (unused u r k holes).get

def second (u r k : Nat) (holes : Family) :=
  fun i => lookup u holes (primary u r k holes i)

def field (u r k : Nat) (holes : Family) :=
  program u r (primary u r k holes) (second u r k holes) (fun _ => true)
    (primary u r k holes)

theorem owner_mem (i : Fin (unused u r k holes).length) :
    primary u r k holes i ∈ unused u r k holes := by
  exact List.get_mem _ _

theorem issued (u r k : Nat) (holes : Family) :
    Labels (grid u r) k (primary u r k holes) := by
  have t (i : Fin (unused u r k holes).length) := mem_layer.mp (available_name.mp (owner_mem i)).1
  refine ⟨fun i => (t i).1,fun i => (t i).2,?_⟩
  intro i j e
  have z := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp
    (available_unique (u:=u) (r:=r) (k:=k) (holes:=holes)))
  rcases Nat.lt_trichotomy i.val j.val with p|p|p
  · exact (z _ _ i.isLt j.isLt p e).elim
  · exact Fin.ext p
  exact (z _ _ j.isLt i.isLt p e.symm).elim

theorem Pack.book (h : Pack u r k holes) :
    Book u r (primary u r k holes) (second u r k holes) := by
  have m := issued u r k holes
  refine form m (fun i => h.lookup_matches (owner_mem i)) ?_
  intro i j e
  unfold second at e
  rcases lookup_cases (u:=u) (holes:=holes) (x:=primary u r k holes i) with p|q
  · exact m.2.2 _ _ (p.symm.trans e)
  exact ((available_name.mp (owner_mem j)).2 (e ▸ q.1)).elim

theorem all_primary : names (primary u r k holes) = unused u r k holes := by
  unfold names
  apply List.ext_getElem
  · simp
  intro i h p
  rw [List.getElem_map,List.getElem_finRange]
  rfl

theorem Pack.all_others (h : Pack u r k holes) :
    (others u holes).Nodup ∧ (others u holes).length = degree u k * holes.length := by
  constructor
  · exact flat_unique h.unique (fun _ _ => unique_peers) (fun _ e _ m _ => h.single e m)
  apply flat_size
  intro x m
  obtain ⟨a,b⟩ := h.in_layer m
  rw [peer_count a,b,Int.toNat_natCast]

theorem Pack.active_count (h : Pack u r k holes) :
    volunteers (field u r k holes) =
    ((unused u r k holes).filter (fun x => decide (lookup u holes x ≠ x))).length := by
  conv => rhs; rw [←all_primary,names,List.filter_map,List.length_map]
  unfold volunteers
  congr 1
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp [flex,field,h.book.option,second]

theorem Pack.room (h : Pack u r k holes) :
    volunteers (field u r k holes) = degree u k * holes.length := by
  rw [h.active_count,←h.all_others.2]
  apply Nat.le_antisymm
  · apply List.Nodup.length_le_of_subset (available_unique.sublist List.filter_sublist)
    intro x e
    have v := of_decide_eq_true (List.mem_filter.mp e).2
    obtain ⟨p,q⟩ := Or.resolve_left lookup_cases v
    exact List.mem_flatMap.mpr ⟨_,p,q⟩
  apply h.all_others.1.length_le_of_subset
  intro x e
  obtain ⟨y,z,p⟩ := List.mem_flatMap.mp e
  have a := h.away z p
  refine List.mem_filter.mpr ⟨a,decide_eq_true ?_⟩
  rw [h.at_one z p]
  exact fun m => (available_name.mp a).2 (m ▸ z)

end Pinwheel.Collective.Subscription
