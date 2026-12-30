import Pinwheel.Collective.FrontTrace

/-! Reference feasibility with arbitrary input and output placements. -/
namespace Pinwheel.Collective.Front

open Synthesis

variable {k m h b i j l r z B : Int} {w f g : Map} {n t : Nat}

/-- h logical labels embedded in k physical phases. The period
convention also records the chosen number of turns. -/
structure Placement (k h : Int) (P : Map) : Prop where
  labels : 0 < h
  step : ∀ i, P i < P (i+1)
  turn : Period h k P

/-- Reference movement serving all h starts. -/
def Carries (k : Int) (P Q w : Map) (n : Nat) :=
  ∃ ds, ds.length = n ∧ (∀ d ∈ ds, Date k w d) ∧ ∀ i, run ds (P i) = Q i

structure Room (P Q w : Map) (n : Nat) : Prop where
  fast : ∀ i, Q i ≤ P i+n
  slow : ∀ i j, i ≤ j → w (Q j+1)-w (P i) ≤ j-i → (n : Int) ≤ Q j-P i-(j-i)

variable {P Q : Map}

def Pairs (P w : Map) (t : Nat) (j z : Int) :=
  ∃ i, i ≤ j ∧ z ≤ P i+(j-i)+t ∧ w z-w (P i) ≤ j-i

theorem Placement.gap (a : Placement k h P) (le : i ≤ j) : j-i ≤ P j-P i := by
  refine interval (P := fun x => x-i ≤ P x-P i) (by omega) ?_ le
  intro x u ih
  have := a.step x; omega

theorem Placement.size (a : Placement k h P) : h ≤ k := by
  have := a.gap (i := 0) (j := 0+h) (by have := a.labels; omega)
  rw [a.turn] at this; omega

theorem Placement.layer (a : Placement k h P) (b : Placement k h Q)
    {c : Map} (v : Model k r m f c w) (along : ∀ i, f (P i) = Q i)
    (le : i ≤ j) : j-i ≤ c (P j)-c (P i) := by
  refine interval (P := fun x => x-i ≤ c (P x)-c (P i)) (by omega) ?_ le
  intro x u ih
  have move := a.step x
  have increase := b.step x
  have sep := v.cuts.sorted (P x) (P (x+1)) (by omega)
  by_cases same : c (P x) = c (P (x+1))
  · have := v.flat (by omega) same
    rw [along,along] at this; omega
  omega

theorem Carries.room (src : Placement k h P) (dst : Placement k h Q)
    (cal : Waits k m w) (works : Carries k P Q w n) : Room P Q w n := by
  obtain ⟨ds,len,valid,values⟩ := works
  have model := cal.model (run.lift valid)
  have good := necessary model ⟨ds,len,valid,rfl⟩
  constructor
  · intro x
    rw [← values]; exact good.fast _
  intro i j le few
  have := src.gap le
  have height := src.layer dst model values le
  rw [← values] at few
  have slow := good.slow (P i) (P j) (by omega) (by omega)
  rw [values] at slow
  omega

theorem Placement.existsPeak (src : Placement k h P) (w : Map) (t j) :
    ∃ x, Pairs P w t j x ∧ ∀ z, Pairs P w t j z → z ≤ x := by
  apply boundedMaximum (j := P j) (t := t)
  · exact ⟨j,by omega,by omega,by omega⟩
  rintro z ⟨i,le,hi,_⟩
  have := src.gap le; omega

noncomputable def Placement.peak (src : Placement k h P) (w : Map) (t : Nat) (j : Int) :=
  Classical.choose (src.existsPeak w t j)

variable (src : Placement k h P)

theorem Placement.hit (w t j) : Pairs P w t j (src.peak w t j) := by
  exact (Classical.choose_spec (src.existsPeak w t j)).1

theorem Placement.maximal (hit : Pairs P w t j z) : z ≤ src.peak w t j := by
  exact (Classical.choose_spec (src.existsPeak w t j)).2 _ hit

theorem Placement.bounds (w t j) : P j ≤ src.peak w t j ∧ src.peak w t j ≤ P j+t := by
  refine ⟨src.maximal ⟨j,by omega,by omega,by omega⟩,?_⟩
  obtain ⟨i,le,_,_⟩ := src.hit w t j
  have := src.gap le; omega

theorem Placement.ending (u : UnitSteps w) (ok : Room P Q w n) (j) :
    src.peak w n j ≤ Q j := by
  apply Int.le_of_not_gt
  intro large
  obtain ⟨i,le,_,few⟩ := src.hit w n j
  have := u.sorted (Q j+1) (src.peak w n j) (by omega)
  have := ok.slow _ _ le (by omega); omega

theorem Placement.move (u : UnitSteps w) (t j) :
    src.peak w t j ≤ src.peak w (t+1) j ∧ src.peak w (t+1) j ≤ src.peak w t j+1 := by
  constructor
  · obtain ⟨i,le,_,few⟩ := src.hit w t j
    exact src.maximal ⟨i,le,by omega,few⟩
  obtain ⟨i,le,_,few⟩ := src.hit w (t+1) j
  have := u.sorted (src.peak w (t+1) j-1) (src.peak w (t+1) j) (by omega)
  have small : src.peak w (t+1) j-1 ≤ src.peak w t j := src.maximal ⟨i,le,by omega,by omega⟩
  omega

theorem Placement.room (u : UnitSteps w) (t) (le : i ≤ j) :
    src.peak w t i + (j-i) ≤ src.peak w t j := by
  obtain ⟨a,lo,_,_⟩ := src.hit w t i
  have := u.bound (show src.peak w t i ≤ src.peak w t i + (j-i) by omega)
  exact src.maximal ⟨a,by omega,by omega,by omega⟩

theorem Placement.force (eq : w (src.peak w t j+1) = w (src.peak w t j)) :
    src.peak w t j+1 ≤ src.peak w (t+1) j := by
  obtain ⟨i,le,hi,few⟩ := src.hit w t j
  exact src.maximal ⟨i,le,by omega,by omega⟩

theorem Placement.period (rep : Period k m w) (t) : Period h k (src.peak w t) := by
  intro x
  apply Int.le_antisymm
  · obtain ⟨i,le,dist,few⟩ := src.hit w t (x+h)
    have val : src.peak w t (x+h)-k ≤ src.peak w t x := by
      apply src.maximal
      refine ⟨i-h,by omega,?_,?_⟩
      · rw [src.turn.back]; omega
      rw [src.turn.back,rep.back,rep.back]; omega
    omega
  obtain ⟨i,le,dist,few⟩ := src.hit w t x
  apply src.maximal
  refine ⟨i+h,by omega,?_,?_⟩
  · rw [src.turn]; omega
  rw [src.turn,rep,rep]; omega

end Pinwheel.Collective.Front
