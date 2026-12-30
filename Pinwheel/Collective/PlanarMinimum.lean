import Pinwheel.Collective.PlanarGate

/-! A nonempty set of paths clearing the earlier cells has a pointwise least member. -/
namespace Pinwheel.Collective.Planar

open Synthesis

variable {D : Grid} {p q r : Track} {G : Paths} {i j a b u v x y : Int} {t z : Nat}

structure Candidate (D : Grid) (G : Paths) (i j : Int) (p : Track)
    : Prop extends Path D i j p where
  clear : Clears D G i j p

theorem Path.bounds (l : Path D i j p) (time : t ≤ D.n) :
    D.P i ≤ p t ∧ p t ≤ D.P i+t := by
  induction t
  · simp [l.start]
  rename_i s ih
  have := l.motion s time; have := ih (by omega); omega

theorem Candidate.combine (l : Candidate D G i j p) (h : Candidate D G i j q) :
    Candidate D G i j (fun t => min (p t) (q t)) := by
  refine ⟨l.toPath.min h.toPath (Int.le_refl _) (Int.le_refl _),?_⟩
  intro a b c start low t time
  have := l.clear _ _ c start low t time; have := h.clear _ _ c start low t time; dsimp only; omega

theorem Candidate.atTime (l : Candidate D G i j p) (time : t ≤ D.n) :
    ∃ q, Candidate D G i j q ∧ ∀ r, Candidate D G i j r → q t ≤ r t := by
  let P : Int → Prop := fun x => ∃ q, Candidate D G i j q ∧ -q t = x
  have top : ∀ z, P z → z ≤ -p t+t := by
    rintro z ⟨r,h,rfl⟩; have := l.bounds time; have := h.bounds time; omega
  obtain ⟨_,⟨q,a,rfl⟩,best⟩ := boundedMaximum (P := P) ⟨p,l,rfl⟩ top
  exact ⟨q,a,fun r h => by have := best _ ⟨r,h,rfl⟩; omega⟩

theorem Candidate.through (l : Candidate D G i j p) (time : t ≤ D.n) :
    ∃ q, Candidate D G i j q ∧ ∀ r, Candidate D G i j r → ∀ s, s ≤ t → q s ≤ r s := by
  induction t
  · refine ⟨p,l,?_⟩; intro r h s z; have : s = 0 := by omega
    rw [this,l.start,h.start]; omega
  rename_i t ih
  obtain ⟨q,a,best⟩ := ih (by omega)
  obtain ⟨r,b,last⟩ := l.atTime time
  refine ⟨_,a.combine b,?_⟩
  intro v c s z
  by_cases stop : s ≤ t
  · have := best v c s stop; omega
  have eq : s = t+1 := by omega
  subst s; have := last v c; omega

end Pinwheel.Collective.Planar
