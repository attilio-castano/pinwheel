import Pinwheel.Collective.Planar

/-! Least routes with inverted endpoints can meet, then separate, only in that order. -/
namespace Pinwheel.Collective.Planar

open Synthesis

variable {D : Grid} {p q r : Track} {G : Paths} {i j a b u v x y : Int} {t z : Nat}

/-- The earlier input has the later target. Once ahead it
cannot fall back, even into a tie. -/
structure Cross (D : Grid) (p q : Track) : Prop where
  weak : ∀ t z, t ≤ z → z ≤ D.n → q t ≤ p t → q z ≤ p z
  strict : ∀ t z, t ≤ z → z ≤ D.n → q t < p t → q z < p z

def Prior (D : Grid) (G : Paths) (x : Int) :=
  ∀ i j a b, Cell D i j → Cell D a b → i ≤ a → b ≤ j → i+a < x →
    Cross D (G i j) (G a b)

variable (g : Least D G)
include g

theorem Least.left (ih : Prior D G x) (l : Cell D i j) (r : Cell D a b)
    (le : i+a < x) (lt : i < a) (earlier : G i j z < G a b z)
    (first : t ≤ z) (late : z ≤ D.n) : G i j t < G a b t := by
  by_cases ij : j < b
  · exact g.earlier r _ _ l lt ij t (by omega)
  apply Int.lt_of_not_ge
  intro large
  have := (ih _ _ _ _ l r (by omega) (by omega) le).weak t z first late large; omega

theorem Least.right (ih : Prior D G x) (l : Cell D i j) (r : Cell D a b)
    (le : i+a < x) (lt : b < j) (earlier : G a b t < G i j t)
    (first : t ≤ z) (late : z ≤ D.n) : G a b z < G i j z := by
  by_cases ai : a < i
  · exact g.earlier l _ _ r ai lt z late
  exact (ih _ _ _ _ l r (by omega) (by omega) le).strict t z first late earlier

private theorem Least.next (ih : Prior D G (i+a)) (l : Cell D i j) (r : Cell D a b)
    (start : i ≤ a) (endAt : b ≤ j) : Cross D (G i j) (G a b) := by
  constructor
  · intro t z le time hit
    have valid := (g.path r).after (g.path l) endAt hit (by omega)
    suffices Clears D G a b (after (G a b) (G i j) t) by
      have := g.least r valid this z time
      rw [after,if_pos le] at this; omega
    intro u v c lt low s hs
    have := g.earlier r _ _ c lt low s hs
    unfold after; split
    · rename_i near
      have atT := g.earlier r _ _ c lt low t (by omega)
      have := g.right ih l c (by omega) (by omega) (by omega) near hs; omega
    exact this
  intro t z le time hit
  apply Int.lt_of_not_ge; intro opposite
  have valid := (g.path l).before (g.path r) start opposite time
  suffices Clears D G i j (before (G i j) (G a b) z) by
    have := g.least l valid this t (by omega)
    rw [before,if_pos le] at this; omega
  intro u v c lt low s hs
  have := g.earlier l _ _ c lt low s hs
  unfold before; split
  · rename_i near
    have atZ := g.earlier l _ _ c lt low z time
    have := g.left ih c r (by omega) (by omega) (by omega) near time; omega
  exact this

theorem Least.prior (x) : Prior D G x := by
  suffices ∀ n : Nat, Prior D G n by
    intro i j a b l r s e lt; exact this x.toNat _ _ _ _ l r s e (by omega)
  intro n; induction n
  · intro i j a b l r _ _ lt; have := l.lo; have := r.lo; omega
  rename_i n ih
  intro i j a b l r s e lt
  apply g.next _ l r s e
  intro i j a b c d u v small; exact ih _ _ _ _ c d u v (by omega)

theorem Least.cross (l : Cell D i j) (r : Cell D a b) (start : i ≤ a)
    (endAt : b ≤ j) : Cross D (G i j) (G a b) := by
  exact g.prior (i+a+1) _ _ _ _ l r start endAt (by omega)

end Pinwheel.Collective.Planar
