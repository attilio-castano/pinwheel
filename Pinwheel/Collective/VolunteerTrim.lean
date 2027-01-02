import Pinwheel.Collective.VolunteerRoster

/-! Remove participants or withdraw their second addresses. The two commands
keep all private calls and preserve consent on every remaining group. -/
namespace Pinwheel.Collective.Volunteer

open Stars Subscription

variable {n m g c : Nat} {i j k : Fin n} {home backup : Fin n → Name}
  {onAir : Fin n → Bool} {sub : List (Fin n)}

def keep (sub : List (Fin n)) (home backup : Fin n → Name) (i : Fin n) :=
  if i ∈ sub then backup i else home i

theorem Roster.trim (s : Roster home backup) (sub : List (Fin n)) :
    Roster home (keep sub home backup) := by
  refine ⟨⟨s.valid.single,?_,?_⟩,s.level⟩
  · intro i
    unfold keep
    split
    · exact s.valid.neighbors i
    exact ⟨(s.valid.neighbors i).1,.inl rfl⟩
  intro i j e
  unfold keep at e
  split at e
  · exact s.valid.compatible _ _ e
  exact s.valid.single _ _ e

theorem Roster.remove (s : Roster home backup) (q : m ≤ n) :
    Roster (fun i => home (Fin.castLE q i)) (fun i => backup (Fin.castLE q i)) := by
  refine ⟨⟨?_,fun i => s.valid.neighbors _,?_⟩,fun i => s.level _⟩
  · intro i j e
    exact Fin.ext (congrArg (@Fin.val n) (s.valid.single _ _ e))
  intro i j e
  exact Fin.ext (congrArg (@Fin.val n) (s.valid.compatible _ _ e))

theorem trim_count (t : sub ⊆ willing home backup) (q : sub.Nodup) :
    (willing home (keep sub home backup)).length = sub.length := by
  have a (i : Fin n) : i ∈ willing home (keep sub home backup) ↔ i ∈ sub := by
    rw [listed_iff,keep]
    by_cases e : i ∈ sub
    · simp [e,listed_iff.mp (t e)]
    simp [e]
  have z : (willing home (keep sub home backup)).Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)
  exact Nat.le_antisymm (z.length_le_of_subset (fun i => (a i).mp))
    (q.length_le_of_subset (fun i => (a i).mpr))

theorem Offers.weaken (h : Offers n m) (e : c ≤ m) : Offers n c := by
  obtain ⟨home,backup,s,rfl⟩ := h
  let t := (willing home backup).take c
  have q := List.take_sublist c (willing home backup)
  have z : (willing home backup).Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)
  refine ⟨_,_,s.trim t,?_⟩
  rw [trim_count q.subset (z.sublist q),List.length_take,Nat.min_eq_left e]

theorem all_seats (g : Nat) : Roster (homes g) (alternates g) := by
  exact ⟨book g,fun i => (mem_layer.mp (listed i).1).2⟩

theorem count (q : g ≤ 45) : (willing (homes g) (alternates g)).length = 8*g := by
  exact (all_seats g).credit.symm.trans (curve q).2.2

theorem everyone (q : n ≤ 360) : Offers n n := by
  have z : seats 45 = 360 := (full (fun _ => true)).1
  have e : n ≤ seats 45 := by omega
  have h := count (g:=45) (by decide)
  have t : willing (homes 45) (alternates 45) = List.finRange (seats 45) :=
    List.Sublist.eq_of_length List.filter_sublist (by rw [List.length_finRange]; omega)
  refine ⟨_,_,(all_seats 45).remove e,?_⟩
  unfold willing
  rw [List.filter_eq_self.mpr, List.length_finRange]
  intro i _
  have a : Fin.castLE e i ∈ willing (homes 45) (alternates 45) := by rw [t]; simp
  exact decide_eq_true (listed_iff.mp a)

theorem offer (q : c ≤ n) (p : 8*n + c ≤ 3240) : Offers n c := by
  by_cases b : n ≤ 360
  · exact (everyone b).weaken q
  let g := 405-n
  have a : g ≤ 45 := by unfold g; omega
  have e : seats g = n := by have := population a; unfold g at *; omega
  have z : Offers (seats g) (8*g) := ⟨_,_,all_seats g,count a⟩
  rw [e] at z
  exact z.weaken (by unfold g; omega)

theorem frontier : Supports 25 n c ↔ c ≤ n ∧ 8*n + c ≤ 3240 := by
  exact ⟨necessary,fun h => (offer h.1 h.2).supports⟩

theorem useful : Supports 25 n c ↔ Offers n c := by
  exact ⟨fun h => offer (necessary h).1 (necessary h).2,Offers.supports⟩

end Pinwheel.Collective.Volunteer
