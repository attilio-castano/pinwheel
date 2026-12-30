import Pinwheel.Collective.FrontLayout

/-! Interpolate the least forced motion and the last chance to reach a destination. -/
namespace Pinwheel.Collective.Front

open Synthesis

variable {k m h b i j l r z B : Int} {w f g : Map} {n t : Nat}

variable {P Q : Map} (src : Placement k h P)

noncomputable def Placement.lane (Q w : Map) (n : Nat) : Paths :=
  fun t i => max (src.peak w t i) (wall n Q t i)

theorem Placement.start (ok : Room P Q w n) (i) :
    src.lane Q w n 0 i = P i := by
  have := src.bounds w 0 i
  have := ok.fast i
  unfold Placement.lane wall; omega

theorem Placement.finish (u : UnitSteps w) (ok : Room P Q w n) (i) :
    src.lane Q w n n i = Q i := by
  have := src.ending u ok i
  unfold Placement.lane wall; omega

theorem Placement.spacing (dst : Placement k h Q) (u : UnitSteps w) (n t) (lt : i < j) :
    src.lane Q w n t i < src.lane Q w n t j := by
  have := src.room u t (Int.le_of_lt lt)
  have := dst.gap (Int.le_of_lt lt)
  unfold Placement.lane wall; omega

theorem Placement.lines (dst : Placement k h Q) (cal : Waits k m w) (n) :
    Lines k h n w (src.lane Q w n) := by
  refine ⟨cal.positive,⟨m,cal.waits⟩,?_,?_,?_⟩
  · intro t _ i j lo lt hi
    have := src.spacing dst cal.unit n t (show j < i+h by omega)
    refine ⟨src.spacing dst cal.unit n t lt,?_⟩
    unfold Placement.lane wall at *
    rw [dst.turn,src.period cal.waits] at this; omega
  · intro t _ i _ _
    have := src.move cal.unit t i
    unfold Placement.lane wall; omega
  intro t _ i _ _ idle
  have reach : src.lane Q w n t i = src.peak w t i := by
    unfold Placement.lane wall at *; omega
  rw [reach]
  have := cal.unit (src.peak w t i)
  by_cases same : w (src.peak w t i+1) = w (src.peak w t i)
  · have := src.force same
    unfold Placement.lane at *; omega
  omega

structure Speed (h B : Int) (P Q : Map) (n : Nat) : Prop where
  top : ∀ i, 0 ≤ i → i < h → Q (min (h-1) (i+B)) ≤ P i+n

def Universal (k h B : Int) (P Q w : Map) (n : Nat) :=
  ∀ f, Catalan.Offer h B f → ∃ ds, ds.length = n ∧ (∀ d ∈ ds, Date k w d) ∧
    ∀ i, 0 ≤ i → i < h → run ds (P i) = Q (f i)

include src

theorem Placement.mono (le : i ≤ j) : P i ≤ P j := by
  have := src.gap le; omega

theorem Placement.order (i j) (lo : 0 ≤ i) (le : i ≤ j) (hi : j < h) :
    P i ≤ P j ∧ P j ≤ P i+k := by
  have := src.mono (show j ≤ i+h by omega)
  rw [src.turn] at this; exact ⟨src.mono le,this⟩

variable (dst : Placement k h Q)
include dst

theorem Placement.cover {ds : List Map} (valid : ∀ d ∈ ds, Date k w d)
    (c : ∀ i, 0 ≤ i → i < h → run ds (P i) = Q i) (i) : run ds (P i) = Q i := by
  obtain ⟨a,lo,hi⟩ := window src.labels 0 i
  have := c (i-a*h) (by omega) (by omega)
  rw [src.turn.retreat,(run.period valid).retreat,dst.turn.retreat] at this; omega

theorem Placement.target (cal : Waits k m w) (ok : Room P Q w n)
    (speed : Speed h B P Q n) (o : Catalan.Offer h B f) :
    Target k h n (src.lane Q w n) (Q ∘ f) := by
  constructor
  · intro i lo hi
    rw [src.start ok,src.finish cal.unit ok,Function.comp_apply]
    have := o.delay i lo hi
    exact ⟨dst.mono (by omega),Int.le_trans (dst.mono (by omega)) (speed.top i lo hi)⟩
  intro i j lo lt hi
  have := o.delay i lo (by omega)
  have := o.delay j (by omega) hi
  exact dst.order _ _ (by omega) (o.fifo _ _ lo (by omega) hi) (by omega)

theorem Placement.all (cal : Waits k m w) (ok : Room P Q w n)
    (speed : Speed h B P Q n) : Universal k h B P Q w n := by
  intro f o
  have lines := src.lines dst cal n
  refine ⟨_,word.length _ _ _ _ _,lines.valid (Q ∘ f),?_⟩
  intro i lo hi
  rw [← src.start ok i]
  exact lines.play (src.target dst cal ok speed o) lo hi

theorem Placement.identity (size : 0 ≤ B) (all : Universal k h B P Q w n) :
    Carries k P Q w n := by
  have idOK : Catalan.Offer h B id := by
    constructor <;> intros <;> simp only [id_eq] <;> omega
  obtain ⟨ds,len,valid,v⟩ := all id idOK
  exact ⟨ds,len,valid,src.cover dst valid v⟩

theorem carry_iff (cal : Waits k m w) : Carries k P Q w n ↔ Room P Q w n := by
  refine ⟨Carries.room src dst cal,?_⟩
  intro ok
  apply src.identity dst (B := 0) (by omega)
  apply src.all dst cal ok
  constructor
  intro i _ hi
  rw [Int.min_eq_right (by omega),Int.add_zero]; exact ok.fast i

theorem universal_iff (cal : Waits k m w) (size : 0 ≤ B) :
    Universal k h B P Q w n ↔ Room P Q w n ∧ Speed h B P Q n := by
  refine ⟨?_,fun ⟨ok,speed⟩ => src.all dst cal ok speed⟩
  intro all
  refine ⟨Carries.room src dst cal (src.identity dst size all),⟨?_⟩⟩
  have top : Catalan.Offer h B (fun i => min (h-1) (i+B)) := by
    constructor <;> intros <;> omega
  obtain ⟨ds,len,valid,v⟩ := all _ top
  intro i lo hi
  rw [← v i lo hi]
  exact (necessary (cal.model (run.lift valid)) ⟨ds,len,valid,rfl⟩).fast _

end Pinwheel.Collective.Front
