import Pinwheel.Collective.FlowVeto

/-! One marker for each required person, objectors everywhere else.
Recognize an exact set by the availability of the entire roster. -/
namespace Pinwheel.Collective.Flow.Screen

open Duplex

variable {ι : Type} {g : List ι} {i : ι} [DecidableEq ι] {x k : Mask ι} {is : List ι}

def solo (i : ι) : Mask ι := fun j => j == i

def isolate (g : List ι) (k : Mask ι) : List (Test ι) :=
  match g.filter k with
  | [] => [test everybody everybody]
  | p :: rest => checkWith (rest.map solo) (solo p) everybody (opposite k)

def matchesSet (g : List ι) (k x : Mask ι) := g.all fun i => x i == k i

omit [DecidableEq ι] in
theorem matches_iff (c : Covers g) : matchesSet g k x = true ↔ x = k := by
  rw [matchesSet,List.all_eq_true]
  constructor
  · intro h
    exact funext fun j => beq_iff_eq.mp (h _ (c j))
  rintro rfl j _
  simp

theorem solo_seen (c : Covers g) : seen g x (solo i) = x i := by
  apply Bool.eq_iff_iff.mpr
  simp [seen_iff,solo,c _]

theorem accepts (c : Covers g) (m : g.filter k = i::is) :
    ((is.map solo).all (seen g x) && seen g x (solo i) && !seen g x (opposite k)) = matchesSet g k x := by
  apply Bool.eq_iff_iff.mpr
  have h (j : ι) : k j = true ↔ j = i ∨ j ∈ is := by
    simpa [c j] using (show j ∈ g.filter k ↔ j ∈ i::is by rw [m] <;> rfl)
  simp only [matches_iff c,Bool.and_eq_true,List.all_eq_true,List.mem_map,
    Bool.not_eq_true',←Bool.not_eq_true,seen_iff]
  simp [solo,opposite,c _]
  constructor
  · rintro ⟨⟨s,u⟩,v⟩
    funext j
    have := h j
    grind
  rintro rfl
  simp [h]
  grind

theorem separate (m : g.filter k = i::is) (d : g.Nodup) :
    ApartFrom (solo i) (is.map solo).tail ∧ Outside (solo i) (opposite k) := by
  have b := d.filter k
  rw [m,List.pairwise_cons] at b
  have h := (List.mem_filter.mp (show i ∈ g.filter k by rw [m]; simp)).2
  constructor
  · intro a p
    obtain ⟨j,t,rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail p)
    simp [Outside,solo]
    grind
  simp [Outside,opposite,solo]
  grind

theorem exact_set (c : Covers g) (d : g.Nodup) :
    finish g (enroll x) ((isolate g k).map Test.slot) = flag x (matchesSet g k x) := by
  rw [isolate]
  cases m : g.filter k
  · have e : k = nobody := by
      funext j
      apply Bool.eq_false_iff.mpr
      intro u
      have h : j ∈ g.filter k := List.mem_filter.mpr ⟨c j,u⟩
      simp [m] at h
    have f : matchesSet g k x = (!seen g x everybody) := by
      apply Bool.eq_iff_iff.mpr
      rw [matches_iff c,e]
      simp [funext_iff,seen_iff,nobody,everybody,c _,←Bool.not_eq_true]
    rw [f]
    exact forward_flag (b:=true)
  rename_i i l
  obtain ⟨q,h⟩ := separate m d
  rw [←accepts c m]
  exact veto c q h

theorem isolate_cost : (isolate g k).length ≤ (g.filter k).length + 2 := by
  unfold isolate
  cases g.filter k
  · exact Nat.le_succ _
  simp [checks_length]

end Pinwheel.Collective.Flow.Screen
