import Pinwheel.Collective.CoincidenceSix

/-! A zero block always contributes to the negative bank. Include its row. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot)
variable {n k m p : Nat} {x y z : Label} {l r : List Box}
variable {b : Banks} {bs : List Banks}
open Layers (cube member)
open Rectangle (chunk group groupActive groupSize)
variable {s d e : Nat} {ds : List Nat}

def opposite (s d : Nat) (u : Label) : Box :=
  ⟨fun x => chunk s d x == u, fun y => !dot u (chunk s d y)⟩

def no (s d : Nat) := (cube d).map (opposite s d)

def two (s d e : Nat) : Banks :=
  ⟨group s d ++ group (s+d) e, no s d ++ no (s+d) e⟩

theorem noCount : (no s d).length = 2^d := by
  rw [no,List.length_map,Rectangle.card]

theorem noLaw (h : s+d ≤ x.length) : Rectangle.active (no s d) x y = !dot (chunk s d x) (chunk s d y) := by
  apply Bool.eq_iff_iff.mpr
  rw [Rectangle.active,List.any_eq_true]
  constructor
  · rintro ⟨a,j,w⟩
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp j
    simp only [Box.holds,opposite,Bool.and_eq_true,beq_iff_eq] at w
    rw [w.1]
    exact w.2
  intro w
  have v : chunk s d x ∈ cube d := by
    rw [member,chunk,List.length_take,List.length_drop]
    omega
  refine ⟨_,List.mem_map.mpr ⟨_,v,rfl⟩,?_⟩
  simp [Box.holds,opposite,w]

theorem joined : Rectangle.active (l++r) x y = (Rectangle.active l x y || Rectangle.active r x y) := by
  simp [Rectangle.active]

theorem pairLaw (u : s+d+e ≤ x.length) : hit (two s d e) x y =
    (dot (chunk s d x) (chunk s d y) ^^ dot (chunk (s+d) e x) (chunk (s+d) e y)) := by
  have v : s+d ≤ x.length := by omega
  simp only [hit,two,joined,noLaw u,noLaw v,groupActive u,groupActive v]
  cases dot (chunk s d x) (chunk s d y) <;>
    cases dot (chunk (s+d) e x) (chunk (s+d) e y) <;> rfl

theorem pairCost : size (two s d e) + 2 = 2*(2^d+2^e) := by
  have a : 0 < 2^d := Nat.pow_pos (by decide)
  have t : 0 < 2^e := Nat.pow_pos (by decide)
  simp only [size,two,List.length_append,noCount,groupSize]
  omega

end Pinwheel.Collective.Coincidence
