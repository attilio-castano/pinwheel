import Pinwheel.Collective.PlanarMeet

/-! A bijection between mixed visits and the adjacent comparisons of a strip. -/
namespace Pinwheel.Collective.Planar

open Synthesis

variable {D : Grid} {p q r : Track} {G : Paths} {i j a b u v x y : Int} {t z : Nat}

/-- The two visits naming a decision site, with j the higher target. -/
structure Gate (D : Grid) (G : Paths) (t : Nat) (x i j : Int) : Prop where
  go : Visit D G t x (x+1) i j
  wait : Visit D G t x x i (j-1)

variable (g : Least D G)
include g

theorem Least.gate (time : t < D.n) (l : Visit D G t x (x+1) i j)
    (r : Visit D G t x x a b) : ∃ u v, Gate D G t x u v := by
  obtain ⟨s,e,f,left,right⟩ := g.branch time l r
  have le := (g.compare time left right).2
  have mid : ∀ z, f ≤ z → z ≤ e → Cell D s z ∧ G s z t = x := by
    intro z lo hi
    have c := left.cell.row (by have := right.cell.le; omega) hi
    have := g.monotone right.cell c (Int.le_refl _) lo t (by omega)
    have := g.monotone c left.cell (Int.le_refl _) hi t (by omega)
    have := left.atX; have := right.atX; exact ⟨c,by omega⟩
  apply Classical.byContradiction
  intro bad
  suffices ∀ z, f ≤ z → z ≤ e → Visit D G t x x s z by
    have := (this e (by omega) (by omega)).atY; have := left.atY; omega
  intro z low
  refine interval (P := fun y => y ≤ e → Visit D G t x x s y) (fun _ => right) ?_ low
  intro w lo hit hi
  obtain ⟨c,atX⟩ := mid (w+1) (by omega) hi
  have := (g.path c).motion t time
  by_cases go : G s (w+1) (t+1) = x+1
  · exact (bad ⟨s,w+1,⟨⟨c,atX,go⟩,by simpa using hit (by omega)⟩⟩).elim
  exact ⟨c,atX,by omega⟩

theorem Least.label (time : t < D.n) (l : Gate D G t x i j)
    (r : Gate D G t x a b) : i = a ∧ j = b := by
  have := g.compare time l.go r.wait
  have := g.compare time r.go l.wait
  omega

theorem Least.site (time : t < D.n) (late : z < D.n) (l : Gate D G t x i j)
    (r : Gate D G z y i j) : t = z ∧ x = y := by
  have key := (g.cross l.go.cell l.wait.cell (Int.le_refl _) (by omega)).strict
  have lt : t = z := by
    rcases Nat.lt_trichotomy t z with before|eq|after
    · have := key (t+1) z before (by omega) (by rw [l.go.atY,l.wait.atY]; omega)
      rw [r.go.atX,r.wait.atX] at this; omega
    · exact eq
    have := key (z+1) t after (by omega) (by rw [r.go.atY,r.wait.atY]; omega)
    rw [l.go.atX,l.wait.atX] at this; omega
  subst z; exact ⟨rfl,l.go.atX.symm.trans r.go.atX⟩

theorem Least.realize (c : Cell D i j) (above : i < j) :
    ∃ t x, t < D.n ∧ Gate D G t x i j := by
  have d := c.row (b := j-1) (by omega) (by omega)
  apply Classical.byContradiction
  intro bad
  suffices ∀ t, t ≤ D.n → G i (j-1) t = G i j t by
    have := this D.n (by omega)
    rw [(g.path c).finish,(g.path d).finish] at this
    have := D.dst.gap (i := j-1) (j := j) (by omega); omega
  intro n; induction n
  · intro _; rw [(g.path c).start,(g.path d).start]
  rename_i t ih
  intro time
  have eq := ih (by omega)
  have := (g.path c).motion t time; have := (g.path d).motion t time
  have := g.monotone d c (Int.le_refl _) (by omega) (t+1) time
  apply Classical.byContradiction; intro diff
  exact bad ⟨t,G i j t,time,⟨⟨c,rfl,by omega⟩,⟨d,eq,by omega⟩⟩⟩

end Pinwheel.Collective.Planar
