import Pinwheel.Collective.CrossingLayers

/-! A triangular family indexed by elements of any finite partial order.
Apply it to supported private tables, with no enumeration of transcripts. -/
namespace Pinwheel.Collective.Crossing

open Conversation
open Classical

variable {X : Type} {m n p q d : Nat} {fs : List (X → Bool)}
open Layers

def Maximum (r : X → X → Prop) (u : List X) (x : X) :=
  x ∈ u ∧ ∀ y ∈ u, r x y → y = x

variable {r : X → X → Prop}
variable (trans : ∀ {x y z}, r x y → r y z → r x z)
variable (anti : ∀ {x y}, r x y → r y x → x = y)

include trans anti

theorem existsMax (u : List X) (ne : u ≠ []) : ∃ x, Maximum r u x := by
  induction u
  · contradiction
  rename_i x u ih
  by_cases empty : u = []
  · subst u; exact ⟨x,by simp [Maximum]⟩
  obtain ⟨z,mem,top⟩ := ih empty
  by_cases last : r z x
  · refine ⟨x,List.mem_cons_self .., ?_⟩; intro y hit le
    rcases List.mem_cons.mp hit with rfl|inside
    · rfl
    have eq := top _ inside (trans last le); subst y; exact anti last le
  refine ⟨z,List.mem_cons_of_mem _ mem,?_⟩; intro y hit le
  rcases List.mem_cons.mp hit with rfl|inside
  · contradiction
  exact top _ inside le

theorem width (ref : ∀ a, r a a) (u : List X) (nodup : u.Nodup)
    (rows : ∀ a ∈ u, In fs (fun b => r b a)) : u.length ≤ fs.length := by
  generalize eq : u.length = d
  induction d generalizing fs u
  · exact Nat.zero_le _
  rename_i d ih
  obtain ⟨x,mem,top⟩ := existsMax (r := r) trans anti u (by intro e; rw [e] at eq; contradiction)
  obtain ⟨p,inFs,pivot⟩ := Span.pivot (rows x mem) (a := x) (decide_eq_true (ref x))
  obtain ⟨l,h,rfl⟩ := List.append_of_mem inFs
  have reduced : ∀ y ∈ u.erase x, In ((l++h).map (Span.clear x p)) (fun b => r b y) := by
    intro y alive; obtain ⟨diff,yes⟩ := nodup.mem_erase_iff.mp alive
    exact Span.prune (rows y yes) pivot (decide_eq_false fun le => diff (top y yes le))
  have num := ih _ (nodup.erase x) reduced (by rw [List.length_erase_of_mem mem,eq, Nat.add_sub_cancel])
  simp only [List.length_map, List.length_append, List.length_cons] at num ⊢; omega

omit trans anti

namespace Layers

variable {g : Layers m}

theorem rankNo {fs : List ((g.via n).Offer → Bool)}
    (cols : ∀ y : (g.via n).Offer, In fs fun x => ¬ (g.via n).succeeds x y)
    {u : List (g.via n).Offer} (unique : u.Nodup) (ok : ∀ x ∈ u, (g.via n).Core x) :
    u.length ≤ fs.length :=
  width (r := fun b a => (g.via n).Le a b) (fun f h => h.trans f) (fun f h => h.anti f)
    Le.refl u unique fun x mem => (ok x mem).negative id cols

theorem rankYes {fs : List (g.Offer → Bool)}
    (cols : ∀ y : g.Offer, In fs fun x => g.succeeds x y)
    {u : List g.Offer} (unique : u.Nodup)
    (ok : ∀ x ∈ u, g.Core x ∧ g.succeeds x x) : u.length ≤ fs.length :=
  width (r := fun b a => g.Le a b) (fun f h => h.trans f) (fun f h => h.anti f)
    Le.refl u unique fun x mem => (ok x mem).1.column (ok x mem).2 id cols

theorem positive {fs : List (g.Offer → Bool)}
    (cols : ∀ y : g.Offer, In fs fun x => g.succeeds x y)
    {u : List g.Offer} (unique : u.Nodup)
    (ok : ∀ x ∈ u, g.Core x) : u.length ≤ fs.length+1 := by
  by_cases all : ∀ x ∈ u, g.succeeds x x
  · exact Nat.le_succ_of_le (rankYes cols unique (fun x mem => ⟨ok _ mem,all _ mem⟩))
  simp only [Classical.not_forall] at all
  obtain ⟨a,mem,no⟩ := all
  have active : ∀ x ∈ u.erase a, g.Core x ∧ g.succeeds x x := by
    intro x hit; obtain ⟨ne,inside⟩ := unique.mem_erase_iff.mp hit; refine ⟨ok _ inside,?_⟩
    apply Classical.byContradiction; intro missing; exact ne (((ok _ inside).dead missing a).anti ((ok _ mem).dead no x))
  have smaller := rankYes cols (unique.erase a) active; rw [List.length_erase_of_mem mem] at smaller; omega

end Layers

end Pinwheel.Collective.Crossing
