import Pinwheel.Collective.RectanglePorts

/-! The suffix addresses every planned occurrence once and only once. -/
namespace Pinwheel.Collective.Rectangle

open Standings (Field Member Column)
variable {j k n : Nat} {ls : List (List Box)} {l : List Box} {x y : Label}
variable {i : Port}

theorem current :
    ((listeners j (l::ls)).filter (atSlot j)).map question = l := by
  have a : (subset j l).filter (atSlot j) = subset j l :=
    List.filter_eq_self.mpr fun _ m => (assigned m).1.trans (by simp)
  have b : (listeners (j+1) ls).filter (atSlot j) = [] :=
    List.filter_eq_nil_iff.mpr fun _ m => by simp [(futureSlot m).2 j (by omega)]
  rw [listeners,List.filter_append,a,b,List.append_nil,eachBox]

theorem later (e : j < k) :
    (listeners j (l::ls)).filter (atSlot k) =
      (listeners (j+1) ls).filter (atSlot k) := by
  have a : (subset j l).filter (atSlot k) = [] :=
    List.filter_eq_nil_iff.mpr fun _ m => by simp [(assigned (k:=k) m).1,Nat.ne_of_lt e]
  rw [listeners,List.filter_append,a,List.nil_append]

theorem atNext {p : Field Port} (e : p ∈ groups (j+1) n) :
    (listeners j (l::ls)).filter p = (listeners (j+1) ls).filter p := by
  obtain ⟨k,m,rfl⟩ := List.mem_map.mp e
  obtain ⟨s,_,e⟩ := List.mem_range'.mp m
  exact later (by omega)

theorem placed : panel (listeners j ls) question (groups j ls.length) = ls := by
  induction ls generalizing j
  · rfl
  rename_i l ls ih
  have t : groups j (l::ls).length = atSlot j :: groups (j+1) ls.length := by
    rw [groups,List.length_cons,List.range'_succ,List.map_cons]; rfl
  have h : panel (listeners j (l::ls)) question (groups (j+1) ls.length) = ls := by
    refine Eq.trans ?_ (ih (j:=j+1))
    apply List.map_eq_map_iff.mpr
    intro p m
    rw [atNext m]
  rw [t,panel,List.map_cons,current]
  exact congrArg (List.cons l) h

theorem installed : panel (wiring ls) question (groups 0 ls.length) = ls := by
  refine Eq.trans ?_ (placed (j:=0))
  apply List.map_eq_map_iff.mpr
  intro p m
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
  simp only [wiring,List.filter_cons,atSlot,Bool.false_eq_true,if_false]

theorem dedicated : Checkpoint.Dedicated (wiring ls) reader (groups 0 ls.length) := by
  intro p m i _ e
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
  cases i <;> simp_all [atSlot,reader]

end Pinwheel.Collective.Rectangle
