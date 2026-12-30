import Pinwheel.Collective.FutureRaw

/-! A meet-irreducible has to be hit by a word with a single
changed coordinate. This forces the dual packing. -/
namespace Pinwheel.Collective.Future

open Classical Pooling
variable {A I : Type} {n k : Nat}
variable {L : Order A} {a b x y z : A} {f : A → Prop}
variable {u v : I → Nat} {d : (I → Nat) → A}

def FinitePins (I : Type) := ∃ l : List I, ∀ i, i ∈ l

theorem Raw.witness (r : Raw L d k) (finite : FinitePins I)
    (fit : Legal k u) (fail : ¬L.le x (d u)) : ∃ i, ¬L.le x (d (axis k i (u i))) := by
  apply not_forall.mp
  intro low
  obtain ⟨s,all⟩ := finite
  have eq : slice k u s = u := funext fun j => if_pos (all j)
  apply fail
  exact eq ▸ r.axes fit low s

theorem Raw.point (r : Raw L d k) (finite : FinitePins I) (j : Point L.dual) :
    ∃ i n, n < k ∧ d (axis k i n) = j.val := by
  obtain ⟨p,edge⟩ := j.property
  obtain ⟨u,fit,eq⟩ := r.onto j.val
  have no : ¬L.le p (d u) := by
    rw [eq]
    exact fun le => edge.ne (L.dual.anti edge.lower le)
  obtain ⟨i,miss⟩ := r.witness finite fit no
  refine ⟨i,u i,?_,?_⟩
  · apply Nat.lt_of_le_of_ne (fit i)
    intro e
    have full : axis k i (u i) = fun _ => k := by
      funext a
      simp [axis,e]
    exact miss (full.symm ▸ r.high p)
  have le : L.le j.val (d (axis k i (u i))) := by
    rw [← eq]
    apply r.mono fit (Legal.axis (fit i) i)
    intro a
    by_cases h : a = i
    · simp [axis,h]
    simpa [axis,h] using fit a
  exact byContradiction fun ne => miss (edge.greatest _ le ne)

theorem Raw.pack (r : Raw L d k) (finite : FinitePins I) :
    Nonempty (Packing L.dual I k) := by
  obtain ⟨i,data⟩ := axiomOfChoice (r.point finite)
  obtain ⟨t,h⟩ := axiomOfChoice data
  refine ⟨i,fun j => k-t j,fun j => Nat.sub_pos_of_lt (h j).1,fun _ => Nat.sub_le _ _,?_⟩
  intro x y eq le
  change L.le y.val x.val
  rw [← (h x).2,← (h y).2,eq]
  have u := (h x).1
  have v := (h y).1
  apply r.mono (Legal.axis (Nat.le_of_lt v) _) (Legal.axis (Nat.le_of_lt u) _)
  intro a
  unfold axis
  split <;> omega

end Pinwheel.Collective.Future
