import Pinwheel.Collective.FutureProgram

/-! Allow every raw word. The reduction is a surjective morphism
from coordinatewise minimum, including off the chosen representatives. -/
namespace Pinwheel.Collective.Future

open Classical Pooling
variable {A I : Type} {n k : Nat}
variable {L : Order A} {a b x y z : A} {f : A → Prop}
variable {u v : I → Nat} {d : (I → Nat) → A}

def Legal (k : Nat) (u : I → Nat) :=
  ∀ i, u i ≤ k

def combine (u v : I → Nat) (i : I) := min (u i) (v i)

structure Raw (L : Order A) (d : (I → Nat) → A) (k : Nat) : Prop where
  onto : ∀ y, ∃ u, Legal k u ∧ d u = y
  merge : ∀ u v, Legal k u → Legal k v → d (combine u v) = L.meet (d u) (d v)

noncomputable def axis (k : Nat) (i : I) (t : Nat) (j : I) := if j = i then t else k

noncomputable def slice (k : Nat) (u : I → Nat) (s : List I) (j : I) :=
  if j ∈ s then u j else k

theorem Legal.axis (fit : n ≤ k) (i : I) : Legal k (Future.axis k i n) := by
  intro j
  unfold Future.axis
  split <;> omega

theorem Legal.slice (fit : Legal k u) (s : List I) : Legal k (Future.slice k u s) := by
  intro j
  have := fit j
  unfold Future.slice
  split <;> omega

theorem Legal.combine (fit : Legal k u) (v : I → Nat) : Legal k (Future.combine u v) := by
  exact fun i => Nat.le_trans (Nat.min_le_left _ _) (fit i)

theorem Raw.mono (r : Raw L d k) (h : Legal k u) (g : Legal k v)
    (le : ∀ i, u i ≤ v i) : L.le (d u) (d v) := by
  have eq : combine u v = u := funext (fun i => Nat.min_eq_left (le i))
  have law := r.merge _ _ h g
  rw [eq] at law
  exact law.symm ▸ L.right (d u) (d v)

theorem Raw.high (r : Raw L d k) (x : A) : L.le x (d (fun _ => k)) := by
  obtain ⟨u,fit,rfl⟩ := r.onto x
  exact r.mono fit (fun _ => Nat.le_refl _) fit

theorem Legal.cons (fit : Legal k u) (i : I) (s : List I) :
    Future.slice k u (i::s) = Future.combine (Future.axis k i (u i)) (Future.slice k u s) := by
  funext j
  have := fit j
  simp only [Future.slice,Future.combine,Future.axis,List.mem_cons]
  grind

theorem Raw.axes (r : Raw L d k) (fit : Legal k u)
    (low : ∀ i, L.le x (d (axis k i (u i)))) (s : List I) :
    L.le x (d (slice k u s)) := by
  induction s
  · rw [show slice k u [] = fun _ => k by funext j; simp [slice]]
    exact r.high x
  rename_i i s ih
  rw [fit.cons,r.merge _ _ (Legal.axis (fit i) i) (fit.slice s)]
  exact L.glb.mpr ⟨low i,ih⟩

end Pinwheel.Collective.Future
