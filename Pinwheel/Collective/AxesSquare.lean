import Pinwheel.Collective.AxesValues

/-! For two or more bits at least one nonzero row has even intersection with any given word. -/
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

theorem square (a : y.length = n) (b : 2 ≤ n) :
    ∃ u ∈ nonzero n, dot u y = false := by
  cases y
  · simp at a; omega
  rename_i i y
  cases y
  · simp at a; omega
  rename_i j y
  rw [List.length_cons,List.length_cons] at a
  have w : ∃ s t : Bool, (s || t) = true ∧ (s && i) = (t && j) := by
    cases i <;> cases j <;> decide
  obtain ⟨s,t,u,v⟩ := w
  refine ⟨s::t::zero y.length,kept.mpr ⟨by rw [List.length_cons,List.length_cons,zeros,a],?_⟩,?_⟩
  · rw [←a,zero,zero,List.replicate_succ,List.replicate_succ]
    grind
  rw [dot,dot,zero,Rectangle.dotZero,v,Bool.xor_false,Bool.xor_self]

theorem missing (a : (g y).length = n) (b : 2 ≤ n) (z : t x = true) :
    active (even n g t) x y = true := by
  obtain ⟨v,h,u⟩ := square a b
  exact List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,by simp [neg,Box.holds,u,z]⟩

end Pinwheel.Collective.Axes
