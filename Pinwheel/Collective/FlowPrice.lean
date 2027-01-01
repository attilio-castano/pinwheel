import Pinwheel.Collective.FlowCertificate

/-! Every successful run admits a short positive certificate. If every
person is essential, even the last two slots cannot buy distinct names. -/
namespace Pinwheel.Collective.Flow.Screen

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {x l r : Mask ι}
  {t : Test ι} {w : List (Test ι)} {names : List ι}

theorem Certificate.back (e : Certificate g (act g everybody l t) w names)
    (h : ∀ x r, Same x l r → Same x (act g everybody l t) (act g x r t)) :
    Certificate g l (t::w) names := by
  have a := e.budget
  refine ⟨?_,by simp; omega,fun _ _ _ => ?_,fun _ _ => ?_⟩
  · intro y s m eq
    exact e.adequate _ _ m (h y s eq)
  all_goals rw [List.length_cons] <;> omega

theorem Certificate.lead (e : Certificate g (act g everybody l t) w names)
    (h : Witness g l t i) {j : ι} (a : j ≠ i) (b : act g everybody l t j = true) :
    Certificate g l (t::w) (i::names) := by
  have c := e.budget
  refine ⟨?_,by simp; omega,?_,?_⟩
  · intro y s m eq
    exact e.adequate _ _ (fun _ k => m _ (List.mem_cons_of_mem _ k))
      (eq.via h (m i List.mem_cons_self))
  · intro k m d
    have n : k ≠ i := by have := h.2.1; grind
    have q := e.held k ((List.mem_cons.mp m).resolve_left n) (persists h.heard d)
    simp only [List.length_cons]
    omega
  intro _ r
  have q := e.held j ((List.mem_cons.mp (r j)).resolve_left a) b
  simp only [List.length_cons]
  omega

theorem Certificate.add (e : Certificate g (act g everybody l t) w names) :
    ∃ s, Certificate g l (t::w) s := by
  cases h : yes g everybody l t.fromSet
  · exact ⟨_,e.back fun _ _ eq => eq.no h⟩
  obtain ⟨j,m,_,a,b⟩ := yes_iff.mp h
  have p : Witness g l t j := ⟨m,a,b⟩
  by_cases q : ∃ i, i ≠ j ∧ act g everybody l t i = true
  · obtain ⟨i,c,d⟩ := q
    exact ⟨_,e.lead p c d⟩
  exact ⟨_,e.back fun _ _ eq => eq.small p (fun i c => Bool.eq_false_iff.mpr fun d => q ⟨i,c,d⟩)⟩

theorem support (h : Clear everybody (walk g everybody l w)) :
    FreeRun g l w ∨ ∃ s, Certificate g l w s := by
  induction w generalizing l
  · exact .inl ⟨h, fun _ _ e => e⟩
  rename_i t w ih
  rw [walk_cons] at h
  rcases ih h with free | ⟨_,e⟩
  · cases a : yes g everybody l t.fromSet
    · right
      refine ⟨[], ?_, ?_, ?_, ?_⟩
      · intro y s _ eq
        exact free.2 _ _ ((eq.no a).clear free.1)
      · simp
      · simp
      simp
    exact .inl (free.positive a)
  exact .inr e.add

variable [DecidableEq ι]

def without (i : ι) : Mask ι := fun j => j != i

def RequiresAll (g : List ι) (w : List (Test ι)) :=
  Clear everybody (walk g everybody nobody w) ∧
    ∀ i, ¬Clear (without i) (walk g (without i) nobody w)

theorem vital (q : RequiresAll g w) (h : Certificate g nobody w names) : Covers names := by
  intro j
  apply Classical.byContradiction
  intro m
  apply q.2 j
  apply h.adequate _ _ _ (fun _ _ => rfl)
  intro i b
  simp [without]
  grind

theorem minimum (q : RequiresAll g w) (d : g.Nodup) (ne : g ≠ []) : g.length+2 ≤ w.length := by
  rcases support q.1 with e | ⟨r,h⟩
  · obtain ⟨j,_⟩ := List.exists_mem_of_ne_nil g ne
    exact False.elim (q.2 j (e.2 _ _ (fun _ _ => rfl)))
  have v := vital q h
  have a : g.length ≤ r.length := d.length_le_of_subset (fun i _ => v i)
  have c := h.total (by intro z; simp [z] at a; contradiction) v
  omega

end Pinwheel.Collective.Flow.Screen
