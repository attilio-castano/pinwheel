import Pinwheel.Collective.FrontSlots

/-! The public maximum advance may vary with the starting label. -/
namespace Pinwheel.Collective.Front

open Synthesis

variable {k m h b i j l r z B : Int} {w f g : Map} {n t : Nat}

variable {P Q H : Map} {u q : Nat} {table : Fin q → Map}

open Catalan (Offer Leg earliest)
open Booking (width)

def Covers (k h : Int) (P Q w H : Map) (n : Nat) :=
  ∀ f, Offer h h f → (∀ i, 0 ≤ i → i < h → f i ≤ H i) →
    ∃ ds, ds.length = n ∧ (∀ d ∈ ds, Date k w d) ∧
      ∀ i, 0 ≤ i → i < h → run ds (P i) = Q (f i)

structure Ready (h : Int) (P Q w H : Map) (n : Nat) : Prop where
  identity : Room P Q w n
  limit : ∀ i, 0 ≤ i → i < h → Q (H i) ≤ P i+n

variable (src : Placement k h P) (dst : Placement k h Q)
  (cal : Waits k m w)
include src dst cal

theorem aimAt (a : Ready h P Q w H n) (o : Offer h h f)
    (below : ∀ i, 0 ≤ i → i < h → f i ≤ H i) :
    Target k h n (src.lane Q w n) (Q ∘ f) := by
  constructor
  · intro i lo hi
    rw [src.start a.identity,src.finish cal.unit a.identity]
    exact ⟨dst.mono (o.delay i lo hi).1,Int.le_trans (dst.mono (below i lo hi)) (a.limit i lo hi)⟩
  intro i j lo lt hi
  have := o.delay i lo (by omega); have := o.delay j (by omega) hi
  exact dst.order _ _ (by omega) (o.fifo _ _ lo (by omega) hi) (by omega)

theorem covers_iff (cap : Offer h h H) :
    Covers k h P Q w H n ↔ Ready h P Q w H n := by
  constructor
  · intro all
    have neutral : Offer h h id := by constructor <;> intros <;> simp only [id_eq] <;> omega
    obtain ⟨ds,len,valid,vals⟩ := all _ neutral (fun i l r => (cap.delay i l r).1)
    refine ⟨Carries.room src dst cal ⟨ds,len,valid,src.cover dst valid vals⟩,?_⟩
    obtain ⟨es,sz,ok,work⟩ := all _ cap (fun _ _ _ => Int.le_refl _)
    intro i lo hi
    rw [← work i lo hi]
    exact (necessary (cal.model (run.lift ok)) ⟨es,sz,ok,rfl⟩).fast _
  intro a f o below
  have lines := src.lines dst cal n
  refine ⟨narrow k h (src.lane Q w n) n Q (Q ∘ f),by simp [narrow],lines.narrowValid _ _,?_⟩
  intro i lo hi
  rw [← src.start a.identity i]
  refine lines.narrowPlay (aimAt src dst cal a o below) ?_ (dst.mono (o.delay i lo hi).1) lo hi
  intro j l r; have := o.delay j l r; exact ⟨f j,by omega,by omega,rfl⟩

theorem cell (a : Ready h P Q w H n) (lo : 0 ≤ i) (lt : i < j) (hi : j < h)
    (le : j ≤ H i) : ∃ t x, Site k h n (src.lane Q w n) Q t x i j := by
  apply (src.lines dst cal n).site dst _ _ lo lt hi
  · exact src.finish cal.unit a.identity _
  rw [src.start a.identity]
  exact Int.le_trans (dst.mono le) (a.limit _ lo (by omega))

omit src dst cal

theorem transfer (a : Placement (width u) h P) (d : Placement (width u) h Q)
    (ok : Ready h P Q (even (width u)) H n) (leg : Leg h h table)
    (all : ∀ v i, 0 ≤ i → i < h → table v i ≤ H i) :
    Transfer u h P Q (earliest h h table)
      (stream (width u) h (a.lane Q (even (width u)) n) n Q (project Q table)) := by
  have cal := even.calendar (k := width u) (by have := a.size; have := a.labels; omega)
  have below (j) (lo : 0 ≤ j) (hi : j < h) : earliest h h table j ≤ H j := by
    obtain ⟨v,eq⟩ := (leg.best lo hi).1
    rw [← eq]; exact all v _ lo hi
  constructor
  · intro i lo hi
    have := leg.result.delay i lo hi; omega
  intro i x z lo hi phase
  rw [← a.start ok.identity i] at phase
  refine (a.lines d cal n).thinBooking (aimAt a d cal ok leg.result below) ?_
    (d.mono (leg.result.delay i lo hi).1) (d.group leg) lo hi phase
  intro j l r; have := leg.result.delay j l r
  exact ⟨earliest h h table j,by omega,by omega,rfl⟩

end Pinwheel.Collective.Front
