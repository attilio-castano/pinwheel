import Pinwheel.Collective.PlanarOrder

/-! A shared split always separates two destinations of a single source. -/
namespace Pinwheel.Collective.Planar

open Synthesis

variable {D : Grid} {p q r : Track} {G : Paths} {i j a b u v x y : Int} {t z : Nat}

variable (g : Least D G)
include g

theorem Least.direction (l : Cell D i j) (r : Cell D a b) (time : t < D.n)
    (same : G i j t = G a b t) (move : G a b (t+1) < G i j (t+1)) :
    i ≤ a ∧ b < j := by
  have le : i ≤ a := by
    apply Int.le_of_not_gt
    intro gt
    by_cases below : b < j
    · have := g.earlier l _ _ r gt below t (by omega); omega
    have := (g.cross r l (by omega) (by omega)).weak t (t+1) (by omega) time (by omega)
    omega
  refine ⟨le,?_⟩
  apply Int.lt_of_not_ge; intro low
  have := g.monotone l r le low (t+1) time; omega

private theorem Least.bound (l : Cell D i j) (r : Cell D a b) (time : t ≤ D.n)
    (left : G i j t = x) (right : G a b t = x)
    (c : Cell D u v) (low : u ≤ a) (small : v ≤ j)
    (below : ∀ u' v', Cell D u' v' → u' < u → v' < v → G u' v' t < x)
    (start : i ≤ a) (finish : b ≤ j) : G u v t ≤ x := by
  have cut := (g.path l).max (g.path r) start finish
  have base := (g.path c).min cut low small
  suffices Clears D G u v (fun s => min (G u v s) (max (G i j s) (G a b s))) by
    have := g.least c base this t time; omega
  intro f h d first last s stop
  have here := below f h d first last
  have := g.earlier c _ _ d first last s stop
  dsimp only
  rcases Nat.le_total s t with le|ge
  · have := g.left (g.prior (f+a+1)) d r (by omega) (by omega) (by omega) le time; omega
  have := g.right (g.prior (i+f+1)) l d (by omega) (by omega) (by omega) ge stop; omega

private theorem Least.down (l : Cell D i j) (r : Cell D a b) (time : t ≤ D.n)
    (left : G i j t = x) (right : G a b t = x) (start : i ≤ a) (finish : b ≤ j)
    (c : Cell D u v) (low : u ≤ a) (small : v ≤ j) (large : x ≤ G u v t) :
    ∃ s w, Cell D s w ∧ G s w t = x ∧ ((s = u ∧ w = v) ∨ (s < u ∧ w < v)) := by
  generalize eq : u.toNat = n
  induction n using Nat.strongRecOn generalizing u v
  rename_i n ih
  by_cases below : ∀ u' v', Cell D u' v' → u' < u → v' < v → G u' v' t < x
  · have := g.bound l r time left right c low small below start finish
    exact ⟨u,v,c,by omega,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨s,fail⟩ := Classical.not_forall.mp below
  obtain ⟨w,hit⟩ := Classical.not_forall.mp fail
  have d : Cell D s w := Classical.byContradiction fun bad => hit (fun e => (bad e).elim)
  have before : s < u := Classical.byContradiction (fun bad => hit (fun _ lt => (bad lt).elim))
  have lower : w < v := Classical.byContradiction (fun bad => hit (fun _ _ lt => (bad lt).elim))
  have big : x ≤ G s w t := Int.le_of_not_gt (fun lt => hit (fun _ _ _ => lt))
  have := d.lo
  obtain ⟨f,h,ok,atX,earlier⟩ := ih s.toNat (by omega) d (by omega) (by omega) big rfl
  exact ⟨f,h,ok,atX,.inr (by omega)⟩

omit g

structure Visit (D : Grid) (G : Paths) (t : Nat) (x y i j : Int) : Prop where
  cell : Cell D i j
  atX : G i j t = x
  atY : G i j (t+1) = y

def Branch (D : Grid) (G : Paths) (t : Nat) (x : Int) :=
  ∃ i j b, Visit D G t x (x+1) i j ∧ Visit D G t x x i b

include g

theorem Least.compare (time : t < D.n) (l : Visit D G t x (x+1) i j)
    (r : Visit D G t x x a b) : i ≤ a ∧ b < j := by
  exact g.direction l.cell r.cell time (l.atX.trans r.atX.symm)
    (by rw [l.atY,r.atY]; omega)

theorem Least.branch (time : t < D.n) (l : Visit D G t x (x+1) i j)
    (r : Visit D G t x x a b) : Branch D G t x := by
  generalize length : (a-i+(j-b)).toNat = n
  induction n using Nat.strongRecOn generalizing i j a b
  rename_i n ih
  obtain ⟨start,last⟩ := g.compare time l r
  by_cases same : i = a
  · subst a; exact ⟨_,_,_,l,r⟩
  have top := l.cell.corner start (by have := r.cell.le; omega)
  have high := g.monotone l.cell top start (Int.le_refl _) t (by omega)
  rw [l.atX] at high
  obtain ⟨s,w,c,hit,pos⟩ := g.down l.cell r.cell (by omega) l.atX r.atX start (by omega) top
    (by omega) (by omega) high
  have left : i ≤ s := by
    apply Int.le_of_not_gt
    intro lt; have := g.earlier l.cell _ _ c lt (by omega) t (by omega); rw [l.atX] at this; omega
  have right : b ≤ w := by
    apply Int.le_of_not_gt
    intro lt; have := g.earlier r.cell _ _ c (by omega) lt t (by omega); rw [r.atX] at this; omega
  have := (g.path c).motion t time
  by_cases yes : G s w (t+1) = x+1
  · have m : Visit D G t x (x+1) s w := ⟨c,hit,yes⟩
    have := g.compare time m r
    exact ih (a-s+(w-b)).toNat (by omega) m r rfl
  have m : Visit D G t x x s w := ⟨c,hit,by omega⟩
  have := g.compare time l m
  exact ih (s-i+(j-w)).toNat (by omega) l m rfl

end Pinwheel.Collective.Planar
