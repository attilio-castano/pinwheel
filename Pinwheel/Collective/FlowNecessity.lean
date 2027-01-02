import Pinwheel.Collective.FlowRosterState

/-! The ordered subsequence wake, protect, retire, question is forced
by just one observation. Start empty and end with any mixed roster. -/
namespace Pinwheel.Collective.Flow.Four

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {s : Pool ι}
  {x y a d : Mask ι} {b : Bool}

def Mixed (x : Mask ι) := x ≠ nobody ∧ x ≠ everybody

def reaches (g : List ι) (r : State ι) (w : List (Cmd ι)) (y : Mask ι) :=
  w.foldl (next g) r = (y,nobody)

variable {r : State ι} {w : List (Cmd ι)}

theorem need_question (m : Mixed y) (h : reaches g r w y)
    (e : ¬Mixed r.1 ∨ r.2 ≠ nobody) : ∃ b, [Cmd.question b].Sublist w := by
  induction w generalizing r
  · change r = _ at h
    subst r
    exact False.elim (e.elim (fun p => p m) (fun p => p rfl))
  rename_i p w ih
  change reaches g (next g r p) w y at h
  by_cases q : ∃ b, p = .question b
  · obtain ⟨b,rfl⟩ := q
    exact ⟨b,.cons_cons _ (List.nil_sublist _)⟩
  have t : ¬Mixed (next g r p).1 ∨ (next g r p).2 ≠ nobody := by
    cases p <;> simp only [next,Mixed] at * <;> grind [nobody]
  obtain ⟨b,u⟩ := ih h t
  exact ⟨b,u.cons _⟩

theorem need_retire (m : Mixed y) (h : reaches g r w y)
    (e : ¬Mixed r.1) : ∃ b, [Cmd.retire,.question b].Sublist w := by
  induction w generalizing r
  · change r = _ at h
    subst r
    exact False.elim (e m)
  rename_i p w ih
  change reaches g (next g r p) w y at h
  by_cases q : p = .retire
  · subst p
    obtain ⟨b,u⟩ := need_question m h (by simp [next,Mixed]; grind)
    exact ⟨b,u.cons_cons _⟩
  have t : ¬Mixed (next g r p).1 := by
    cases p <;> simp only [next,Mixed] at * <;> grind
  obtain ⟨b,u⟩ := ih h t
  exact ⟨b,u.cons _⟩

theorem need_protect (m : Mixed y) (h : reaches g r w y)
    (e : ¬Mixed r.1 ∧ ¬Mixed r.2) : ∃ a b, [Cmd.protect a,.retire,.question b].Sublist w := by
  induction w generalizing r
  · change r = _ at h
    subst r
    exact False.elim (e.1 m)
  rename_i p w ih
  change reaches g (next g r p) w y at h
  by_cases q : ∃ a, p = .protect a
  · obtain ⟨a,rfl⟩ := q
    obtain ⟨b,u⟩ := need_retire m h e.1
    exact ⟨a,b,u.cons_cons _⟩
  have t : ¬Mixed (next g r p).1 ∧ ¬Mixed (next g r p).2 := by
    cases p <;> simp only [next,Mixed] at * <;> grind
  obtain ⟨a,b,u⟩ := ih h t
  exact ⟨a,b,u.cons _⟩

theorem forced (c : Covers g) (m : Mixed y) (h : run g (enroll nobody) w = enroll y) :
    ∃ a b, [Cmd.wake,.protect a,.retire,.question b].Sublist w := by
  have z := congrArg view h
  rw [model c,encoded,encoded] at z
  clear h
  induction w
  · exact False.elim (m.1 (congrArg Prod.fst z.symm))
  rename_i p w ih
  rw [List.foldl_cons] at z
  by_cases q : p = .wake
  · subst p
    obtain ⟨a,b,u⟩ := need_protect m (show reaches _ _ _ _ from z) (by simp [next,Mixed]; grind)
    exact ⟨a,b,u.cons_cons _⟩
  have t : next g (nobody,nobody) p = (nobody,nobody) := by
    cases p <;> simp [next,yes,offer,nobody] at *
  rw [t] at z
  obtain ⟨a,b,u⟩ := ih z
  exact ⟨a,b,u.cons _⟩

end Pinwheel.Collective.Flow.Four
