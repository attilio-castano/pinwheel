import Pinwheel.Collective.ValuationShape

/-! Price a pulse in a cancellative commutative monoid. Test only one chain per row. -/
namespace Pinwheel.Collective.Valuation

open Assignment (Plan score evaluate)
variable {α : Type} {xs ys zs : List Nat} {bs cs : List Bool} {ms : List (List Bool)}
  {d k n x y a b i j : Nat}

structure Gauge (α : Type) where
  plus : α → α → α
  value : Nat → α
  assoc : ∀ a b c, plus (plus a b) c = plus a (plus b c)
  comm : ∀ a b, plus a b = plus b a
  cancel : ∀ {a b c}, plus a c = plus b c → a = b
  linear : ∀ a b, value (a+b) = plus (value a) (value b)

variable {p : Gauge α} {f : List Nat → α} {r : Nat → α}

def Modular (p : Gauge α) (k d : Nat) (f : List Nat → α) :=
  ∀ xs ys, Shape k d xs → Shape k d ys →
    p.plus (f xs) (f ys) = p.plus (f (low xs ys)) (f (high xs ys))

def Rises (p : Gauge α) (d : Nat) (r : Nat → α) :=
  ∀ x, 1 ≤ x → x < d → ∃ b : Bool, r (x+1) = p.plus (r x) (p.value b.toNat)

def Steps (p : Gauge α) (k d : Nat) (f : List Nat → α) :=
  ∀ i j, i+j+1 = k → Rises p d fun x => f (axis i j d x)

def slice (f : List Nat → α) (xs : List Nat) := f (1::xs)

theorem Gauge.exchange (p : Gauge α) (x y z : α) :
    p.plus (p.plus x y) z = p.plus (p.plus x z) y := by
  rw [p.assoc,p.comm y z,←p.assoc]

theorem Gauge.swap (p : Gauge α) (w x y z : α) :
    p.plus (p.plus w x) (p.plus y z) = p.plus (p.plus w y) (p.plus x z) := by
  rw [←p.assoc,p.exchange w x y,p.assoc]

theorem Modular.restrict (a : 1 ≤ d) (v : Modular p (k+1) d f) : Modular p k d (slice f) := by
  intro xs ys u w
  simpa [slice,low,high] using v _ _ (u.beginWith a) (w.beginWith a)

theorem Steps.restrict (v : Steps p (k+1) d f) : Steps p k d (slice f) := by
  intro i j e
  simpa [slice,axis,flat,List.replicate_succ] using v (i+1) j (by omega)

theorem Steps.first (v : Steps p (k+1) d f) : Rises p d fun x => f (x::flat d k) := by
  exact v 0 k (by omega)

theorem Modular.split (a : 1 ≤ d) (v : Modular p (k+1) d f) (h : Shape (k+1) d (x::xs)) :
    p.plus (f (x::xs)) (f (1::flat d k)) = p.plus (slice f xs) (f (x::flat d k)) := by
  have g := v _ _ h ((flatShape a (Nat.le_refl _)).beginWith a)
  rw [h.corner.1,h.corner.2] at g
  exact g

end Pinwheel.Collective.Valuation
