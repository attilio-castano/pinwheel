import Pinwheel.Collective.FrontGroup
import Pinwheel.Collective.CatalanArrival

/-! Any layout carrying the identity suffices for the entire bounded FIFO family. -/
namespace Pinwheel.Collective.Front

open Synthesis

variable {k m h b i j l r z B : Int} {w f g : Map} {n t : Nat}

open Catalan (Offer Leg earliest Effect Columns)
open Booking (width)

structure Base (k h b B : Int) (n : Nat) (w : Map) (p : Paths) : Prop where
  lines : Lines k h n w p
  size : h ≤ k
  start : ∀ i, 0 ≤ i → i < h → p 0 i = b+i
  finish : ∀ i, 0 ≤ i → i < h → p n i = b+n-B+i

def aim (b : Int) (n : Nat) (B : Int) (f : Map) : Map := fun i => b+n-B+f i

def Family (k h b B : Int) (n : Nat) (w : Map) :=
  ∀ f, Offer h B f → ∃ ds, ds.length = n ∧ (∀ d ∈ ds, Date k w d) ∧
    ∀ i, 0 ≤ i → i < h → run ds (b+i) = aim b n B f i

variable {p : Paths} {u q : Nat} {table : Fin q → Map}

def lift (b n B) (table : Fin q → Map) (j : Fin q) := aim b n B (table j)

theorem Base.target (a : Base k h b B n w p) (o : Offer h B f) :
    Target k h n p (aim b n B f) := by
  constructor
  · intro i lo hi
    rw [a.start i lo hi,a.finish i lo hi]
    have := o.delay i lo hi; unfold aim; omega
  intro i j lo lt hi
  have := o.fifo i j lo (by omega) hi
  have := o.delay i lo (by omega)
  have := o.delay j (by omega) hi
  have := a.size
  unfold aim; omega

theorem Base.family (a : Base k h b B n w p) : Family k h b B n w := by
  intro f o
  refine ⟨_,word.length _ _ _ _ _,a.lines.valid (aim b n B f),?_⟩
  intro i lo hi
  rw [← a.start i lo hi]
  exact a.lines.play (a.target o) lo hi

theorem minimum (b n) (leg : Leg h B table) :
    Best h (aim b n B (earliest h B table)) (lift b n B table) := by
  intro i lo hi
  obtain ⟨⟨j,win⟩,le⟩ := leg.best lo hi
  unfold lift aim
  refine ⟨⟨j,by rw [win]⟩,?_⟩
  intro v; have := le v; omega

theorem Base.effect (a : Base (width u) h b B n (even (width u)) p) (leg : Leg h B table) :
    Effect u h b (b+n-B) (earliest h B table) (send (width u) h p n (lift b n B table)) := by
  constructor
  · intro i lo hi
    have := leg.result.delay i lo hi; omega
  intro i x z lo hi phase
  rw [← a.start i lo hi] at phase
  exact a.lines.booking (a.target leg.result) (minimum _ _ leg) lo hi phase

end Pinwheel.Collective.Front
