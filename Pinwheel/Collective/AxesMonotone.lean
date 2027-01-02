import Pinwheel.Collective.AxesEarly

/-! A saturated code makes every listener monotone when the first block stays and the second becomes nonzero. -/
namespace Pinwheel.Collective.Axes

open Rectangle (Label Box Board dot sum size mass whole matrix votes hits active Correct)
variable {n d e : Nat} {x z y u v : Label} {l : List Box} {r q : Box}
open Rectangle (collapse Supported Wired)
open Coincidence (Banks hit Coded)
variable {fs : List (Label → Bool)} {b : Banks}

def grows (fs : List (Label → Bool)) (x z : Label) :=
  ∀ p ∈ fs.dropLast, p x = true → p z = true

theorem contained (h : Fixed d e l) (c : Wired (d+e) fs l) (u : fs.length-1 ≤ 2^d-1+(2^e-1))
    (a : x.length = d) (b : z.length = e) : grows fs (x++zero e) (x++z) := by
  have s := disjoint (dense c h)
  have v : (collapse (d+e) fs.dropLast l).length ≤ 2^d-1+(2^e-1) := by
    simpa only [collapse,List.length_map,List.length_dropLast] using u
  intro p m t
  have k : (Box.mk p fun y => l.any (fun r => Rectangle.allows (d+e) p r.a && r.b y)) ∈
      collapse (d+e) fs.dropLast l := List.mem_map_of_mem m
  exact retain s v a b k t

theorem stays (c : Wired n fs l) (p : grows fs x z)
    (a : x.length = n) (b : z.length = n) (h : active l x y = true) : active l z y = true := by
  obtain ⟨r,m,t⟩ := List.any_eq_true.mp h
  simp only [Box.holds,Bool.and_eq_true] at t
  apply List.any_eq_true.mpr
  refine ⟨r,m,?_⟩
  rw [Box.holds,t.2,Bool.and_true]
  rcases (c r m).union with w|w
  · exact w _ b
  obtain ⟨f,v,g,u⟩ := w _ a t.1
  exact u _ b (p f v g)

theorem bothStay (c : Coded n fs b) (p : grows fs x z)
    (a : x.length = n) (v : z.length = n) (h : hit b x y = true) : hit b z y = true := by
  rw [hit,Bool.and_eq_true] at h ⊢
  exact ⟨stays c.1 p a v h.1,stays c.2 p a v h.2⟩

end Pinwheel.Collective.Axes
