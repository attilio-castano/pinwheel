import Pinwheel.Collective.AxesZero

/-! Calculate the two hit patterns at one nonzero entry. -/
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

theorem oddHit (h : (g x).length = n) : active (odd n g) x y = dot (g x) (g y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [odd,active,List.any_map,List.any_eq_true,Function.comp_apply,Box.holds,
    Bool.and_eq_true,pos,beq_iff_eq]
  constructor
  · rintro ⟨w,_,e,b⟩
    rw [e]
    exact b
  intro b
  have e : g x ≠ zero n := by
    intro u
    rw [u,zero,Rectangle.dotZero] at b
    contradiction
  exact ⟨_,kept.mpr ⟨h,e⟩,rfl,b⟩

theorem evenHit (h : g x ∈ nonzero n) (a : t x = false) :
    active (even n g t) x y = (!dot (g x) (g y) || t y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [even,active,List.any_map,List.any_eq_true,Function.comp_apply,Box.holds,
    Bool.and_eq_true,neg,a,Bool.or_false,beq_iff_eq]
  constructor
  · rintro ⟨w,_,e,b⟩
    rw [e]
    exact b
  exact fun b => ⟨_,h,rfl,b⟩

theorem present (a : x.length = d+e) (z : empty d e x = false) :
    first d x ∈ nonzero d ∧ second d x ∈ nonzero e := by
  obtain ⟨u,v⟩ := dimensions a
  simp only [empty,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at z
  exact ⟨kept.mpr ⟨u,z.1⟩,kept.mpr ⟨v,z.2⟩⟩

end Pinwheel.Collective.Axes
