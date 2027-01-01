import Pinwheel.Collective.AxesMarkers

/-! A direct witness for each accepted row using the one zero flag and the nonzero value columns. -/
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

structure Supported (n d : Nat) (fs : List (Label → Bool)) (g : Label → Label)
    (t : Label → Bool) : Prop where
  subset : columns d g ⊆ fs
  flag : t ∈ fs
  correct : ∀ x : Label, x.length = n → (g x).length = d
  marked : ∀ x : Label, g x = zero d → t x = true

theorem atom {f : Label → Bool} (a : f ∈ fs) : Spans n fs f := by
  intro x _ v
  exact ⟨_,a,v,fun y _ b => b⟩

theorem orLeft {f : Label → Bool} (a : f ∈ fs) (b : t ∈ fs) :
    Spans n fs (fun x => f x || t x) := by
  intro x _ v
  rcases Bool.or_eq_true_iff.mp v with u|u
  · exact ⟨f,a,u,fun y _ h => by simp [h]⟩
  exact ⟨t,b,u,fun y _ h => by simp [h]⟩

theorem permitted {f : Label → Bool}
    (h : Supported n d fs g t) (p : ∀ x, f (g x) = true → g x ≠ zero d) :
    Spans n fs (fun x => f (g x)) := by
  intro x a b
  have c := kept.mpr ⟨h.correct x a,p _ b⟩
  refine ⟨_,h.subset (List.mem_map_of_mem c),by simp,?_⟩
  intro y _ k
  change f (g y) = true
  rw [beq_iff_eq.mp k]
  exact b

theorem withFlag {f : Label → Bool} (h : Supported n d fs g t) :
    Spans n fs (fun x => f (g x) || t x) := by
  intro x a b
  by_cases v : t x = true
  · exact ⟨_,h.flag,v,fun y _ k => by simp [k]⟩
  have z : g x ≠ zero d := fun e => v (h.marked _ e)
  have c := kept.mpr ⟨h.correct x a,z⟩
  refine ⟨_,h.subset (List.mem_map_of_mem c),by simp,?_⟩
  intro y _ k
  have u : f (g x) = true := by simpa [v] using b
  simp [beq_iff_eq.mp k,u]

end Pinwheel.Collective.Axes
