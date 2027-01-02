import Pinwheel.Collective.SubscriptionList

/-! At any checked position the alternate is positive and different.
Here and below, all rows have u letters. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool}

def grid (u r : Nat) := List.replicate r u

def choices (u a : Nat) := if a = 0 then [] else (List.range' 1 u).erase a

def peers (u : Nat) : Name → Family
  | [] => []
  | a::x => (choices u a).map (fun b => b::x) ++ (peers u x).map (List.cons a)

def degree (u k : Nat) := k*(u-1)

theorem grid_succ : grid u (r+1) = u :: grid u r := by
  exact List.replicate_succ

theorem in_letters : a ∈ List.range' 1 u ↔ 0 < a ∧ a ≤ u := by
  simp only [List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨i,z,h⟩
    omega
  intro p
  exact ⟨a-1,by omega,by omega⟩

theorem choice : b ∈ choices u a ↔ 0 < a ∧ 0 < b ∧ b ≤ u ∧ a ≠ b := by
  unfold choices
  split
  · simp_all
  rw [(List.nodup_range' 1).mem_erase_iff,in_letters]
  omega

theorem unique_choices : (choices u a).Nodup := by
  unfold choices
  split
  · exact List.nodup_nil
  exact List.Nodup.erase _ (List.nodup_range' 1)

theorem choice_count (lo : 0 < a) (hi : a ≤ u) : (choices u a).length = u-1 := by
  rw [choices, if_neg (by omega), List.length_erase_of_mem (in_letters.mpr ⟨lo,hi⟩),List.length_range']

theorem adjacent : b::y ∈ peers u (a::x) ↔
    b ∈ choices u a ∧ y = x ∨ b = a ∧ y ∈ peers u x := by
  simp [peers]
  grind

theorem unique_peers : (peers u x).Nodup := by
  induction x
  · exact List.nodup_nil
  rename_i a x ih
  rw [peers,List.nodup_append]
  refine ⟨map_unique unique_choices (fun _ _ _ _ e => (List.cons.inj e).1),unique_cons ih,?_⟩
  intro l p v q e
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp p
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp q
  exact (choice.mp m).2.2.2 (List.cons.inj e).1.symm

theorem no_empty_peer : [] ∉ peers u x := by
  cases x <;> simp [peers]

theorem peer_count (h : possible (grid u r) x) : (peers u x).length = degree u (rank x).toNat := by
  induction r generalizing x
  · cases x <;> simp_all [grid,possible,peers,degree,rank]
  rename_i r ih
  rw [grid_succ] at h
  cases x
  · contradiction
  rename_i a x
  rw [possible] at h
  rw [peers,List.length_append,List.length_map,List.length_map,ih h.2,rank]
  split
  · rename_i e
    simp [choices,e]
  rename_i e
  have := h.2.rank_bounds
  rw [choice_count (by omega) h.1,degree,degree,show (rank x + 1).toNat = (rank x).toNat + 1 by omega,Nat.succ_mul,Nat.add_comm]

theorem peer (h : possible (grid u r) x) (e : y ∈ peers u x) :
    possible (grid u r) y ∧ rank y = rank x ∧ x ∈ peers u y := by
  induction r generalizing x y
  · cases x <;> simp_all [grid,possible,peers]
  rename_i r ih
  rw [grid_succ] at h ⊢
  cases x
  · contradiction
  cases y
  · exact (no_empty_peer e).elim
  rename_i a x b y
  rw [possible] at h ⊢
  rw [adjacent] at e ⊢
  rcases e with ⟨p,rfl⟩|⟨rfl,p⟩
  · rw [choice] at p
    refine ⟨⟨p.2.2.1,h.2⟩,?_,.inl ⟨choice.mpr ⟨p.2.1,p.1,h.1,Ne.symm p.2.2.2⟩,rfl⟩⟩
    simp [rank,show b ≠ 0 by omega,show a ≠ 0 by omega]
  obtain ⟨t,m,q⟩ := ih h.2 p
  exact ⟨⟨h.1,t⟩,by simp [rank,m],.inr ⟨rfl,q⟩⟩

end Pinwheel.Collective.Subscription
