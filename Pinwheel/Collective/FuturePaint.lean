import Pinwheel.Collective.FutureParity

/-! Free choice off the join-irreducibles extends uniquely to a
Boolean observation preserving all states. -/
namespace Pinwheel.Collective.Future

open Classical Pooling
variable {A I : Type} {n k : Nat}
variable {L : Order A} {a b x y z : A} {f : A → Prop}

abbrev Free (L : Order A) := {x // ¬ Irred L x}

noncomputable def paint (L : Order A) (g : Free L → Prop) (x : A) : Prop :=
  if h : Irred L x then ¬ paint L g h.choose else g ⟨x,h⟩
termination_by L.index x
decreasing_by exact L.index_lt h.choose_spec.lower h.choose_spec.ne

variable {g : Free L → Prop} {j p : A}

theorem paint.edge (e : Boundary L j p) : paint L g j = (¬ paint L g p) := by
  have h : Irred L j := ⟨p,e⟩
  rw [paint,dif_pos h,h.choose_spec.unique e]

theorem paint.restrict (g : Free L → Prop) (x : Free L) : paint L g x.val = g x := by
  rw [paint,dif_neg x.property]

theorem paint.separates (g : Free L → Prop) : Separates L (paint L g) := by
  apply Flips.separates
  intro j p h
  rw [paint.edge h]
  exact fun eq => iff_not_self (Iff.of_eq eq.symm)

theorem paint.unique (sep : Separates L f) (same : ∀ x : Free L, f x.val = g x) :
    f = paint L g := by
  funext x
  induction x using WellFounded.induction (measure L.index).wf
  rename_i x ih
  by_cases test : Irred L x
  · obtain ⟨p,h⟩ := test
    have atP := ih p (L.index_lt h.lower h.ne)
    have := sep.flips x p h
    rw [paint.edge h,← atP]
    exact propext (by grind)
  exact (same ⟨x,test⟩).trans (paint.restrict g ⟨x,test⟩).symm

end Pinwheel.Collective.Future
