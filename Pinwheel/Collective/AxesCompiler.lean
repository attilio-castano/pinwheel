import Pinwheel.Collective.AxesFilters

/-! One alphabet supports both halves of all four groups. -/
namespace Pinwheel.Collective.Axes

open Rectangle (Label Box Board dot sum size mass whole matrix votes hits active Correct)
variable {n d e : Nat} {x z y u v : Label} {l : List Box} {r q : Box}
open Rectangle (collapse Supported Wired)
open Coincidence (Banks hit Coded)
variable {fs : List (Label → Bool)} {b : Banks}
open Layers (cube member)
open Rectangle (Spans)
open Coincidence (Filters Enough)
variable {g : Label → Label} {t : Label → Bool}

theorem questions (h : Supported n d fs g t) (v : r ∈ odd d g ∨ r ∈ even d g t) :
    Filters n fs r := by
  rcases v with v|v
  · obtain ⟨u,m,rfl⟩ := List.mem_map.mp v
    refine ⟨atom (h.subset (List.mem_map_of_mem m)),permitted (f:=dot u) h ?_⟩
    intro x a z
    rw [z,rightZero] at a
    contradiction
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp v
  exact ⟨orLeft (h.subset (List.mem_map_of_mem m)) h.flag,
    withFlag (f:=fun y => !dot u y) h⟩

theorem oneCode :
    Supported (d+e) d (alphabet d e) (first d) (empty d e) ∧
    Supported (d+e) e (alphabet d e) (second d) (empty d e) := by
  constructor
  · exact ⟨fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h),List.mem_cons_self,
      fun x h => (dimensions h).1,fun x t => by simp [empty,t]⟩
  exact ⟨fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h),List.mem_cons_self,
    fun x h => (dimensions h).2,fun x t => by simp [empty,t]⟩

theorem fits : Enough (d+e) (alphabet d e) [banks d e] := by
  intro l p r v
  obtain ⟨h,u⟩ := oneCode (d:=d) (e:=e)
  simp only [Coincidence.interleave,banks,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl <;> rcases List.mem_append.mp v with v|v
  · exact questions h (.inl v)
  · exact questions u (.inl v)
  · exact questions h (.inr v)
  exact questions u (.inr v)

end Pinwheel.Collective.Axes
