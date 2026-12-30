import Pinwheel.Collective.CatalanStream

/-! Earliest arrival with bounded delays. The last time label can stand for unreachable. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {f g w : Map} {k b i j r s z : Int} {n t : Nat}

/-- A FIFO arrival profile after waiting for any later service.
B is a public upper bound on how far an answer can advance. -/
structure Offer (h B : Int) (f : Map) : Prop where
  delay : ∀ i, 0 ≤ i → i < h → i ≤ f i ∧ f i ≤ i+B ∧ f i < h
  fifo : ∀ i j, 0 ≤ i → i ≤ j → j < h → f i ≤ f j

def extend (h B : Int) (f : Map) (x : Int) :=
  if x < B then 0 else if B+h ≤ x then h-1 else f (x-B)

variable {h B : Int} {p m : Nat} {rows : Fin p → Map}

theorem Offer.extended (o : Offer h B f) (size : 0 < h) (extra : 0 ≤ B) (k) :
    Rule k (extend h B f) := by
  constructor
  · intro y lo hi
    unfold extend
    split
    · omega
    split
    · omega
    have := o.delay (y-B) (by omega) (by omega)
    omega
  intro x y lo le hi
  have left := o.delay (x-B)
  have right := o.delay (y-B)
  unfold extend
  split
  · split
    · omega
    split
    · omega
    have := right (by omega) (by omega); omega
  split
  · split <;> first | omega | (split <;> omega)
  split
  · omega
  split
  · have := left (by omega) (by omega); omega
  exact o.fifo _ _ (by omega) (by omega) (by omega)

theorem extend.atLevel (h B : Int) (f : Map) (lo : 0 ≤ i) (hi : i < h) :
    extend h B f (B+i) = f i := by
  unfold extend
  rw [if_neg (by omega),if_neg (by omega),show B+i-B = i by omega]

open Booking (width)

structure Leg (h B : Int) (rows : Fin p → Map) : Prop where
  providers : 0 < p
  positive : 0 < h
  bound : 0 ≤ B
  offers : ∀ u, Offer h B (rows u)

def liftRows (h B : Int) (rows : Fin p → Map) (u : Fin p) := extend h B (rows u)

def earliest (h B : Int) (rows : Fin p → Map) (i : Int) := pool (liftRows h B rows) (B+i)

theorem Leg.rules (a : Leg h B rows) (k u) : Rule k (liftRows h B rows u) := by
  exact (a.offers u).extended a.positive a.bound k

theorem Leg.best (a : Leg h B rows) (lo : 0 ≤ i) (hi : i < h) :
    (∃ u, rows u i = earliest h B rows i) ∧ ∀ u, earliest h B rows i ≤ rows u i := by
  have := a.bound
  have sol := pool.best (a.rules (h+B)) a.providers (by omega : 0 ≤ B+i) (by omega)
  obtain ⟨⟨u,tie⟩,win⟩ := sol
  have eq (v : Fin p) : liftRows h B rows v (B+i) = rows v i := extend.atLevel _ _ _ lo hi
  refine ⟨⟨u,?_⟩,?_⟩
  · rw [← eq]; exact tie
  intro v; rw [← eq]; exact win v

theorem Leg.result (a : Leg h B rows) : Offer h B (earliest h B rows) := by
  constructor
  · intro y lo hi
    obtain ⟨u,tie⟩ := (a.best lo hi).1
    rw [← tie]
    exact (a.offers u).delay _ lo hi
  intro i j lo le hi
  obtain ⟨u,tie⟩ := (a.best (by omega) hi).1
  rw [← tie]
  exact Int.le_trans ((a.best lo (by omega)).2 u) ((a.offers u).fifo i j lo le hi)

theorem Leg.effect (a : Leg h B rows) (size : B+h ≤ width m)
    (layout : Frame (width m) b n (even (width m))) :
    Effect m h (b+B) (b+n) (earliest h B rows) (layout.send (liftRows h B rows)) := by
  apply (layout.effect (a.rules _)).view
  · intro y lo hi; have := a.bound; omega
  intro y lo hi
  have := a.result.delay y lo hi
  unfold earliest at this
  omega

end Pinwheel.Collective.Catalan
