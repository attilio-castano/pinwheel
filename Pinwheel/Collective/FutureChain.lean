import Pinwheel.Collective.FuturePaint

/-! A time coordinate may hold several irreducible tests. Mark them
in increasing order, allowing unused times. Count nonzero levels. -/
namespace Pinwheel.Collective.Future

open Classical Pooling
variable {A I : Type} {n k : Nat}
variable {L : Order A} {a b x y z : A} {f : A → Prop}

abbrev Point (L : Order A) := {a // Irred L a}

structure Packing (L : Order A) (I : Type) (k : Nat) where
  pin : Point L → I
  mark : Point L → Nat
  pos : ∀ x, 0 < mark x
  bound : ∀ x, mark x ≤ k
  chain : ∀ x y, pin x = pin y → mark x ≤ mark y → L.le x.val y.val

structure Canonical (L : Order A) (e : A → I → Nat) (k : Nat) : Prop where
  cap : Levels e (k+1)
  order : Embeds e L.le
  meet : ∀ x y i, e (L.meet x y) i = min (e x i) (e y i)

variable {e : A → I → Nat}

def detects (L : Order A) (e : A → I → Nat) (j : Point L) (i : I) :=
  0 < e j.val i ∧ ∀ x, e j.val i ≤ e x i → L.le j.val x

theorem Canonical.forces (c : Canonical L e k) (j : Point L) : ∃ i, detects L e j i := by
  obtain ⟨p,edge⟩ := j.property
  have no : ¬ L.le j.val p := fun h => edge.ne (L.anti edge.lower h)
  obtain ⟨i,fail⟩ := not_forall.mp (mt (c.order _ _).mpr no)
  refine ⟨i,by omega,?_⟩
  intro y up
  by_cases h : L.meet j.val y = j.val
  · exact h ▸ L.right j.val y
  have le := edge.greatest _ (L.left _ _) h
  have small := (c.order _ _).mp le i
  rw [c.meet] at small
  omega

theorem Canonical.pack (c : Canonical L e k) : Nonempty (Packing L I k) := by
  obtain ⟨i,w⟩ := axiomOfChoice c.forces
  refine ⟨i,fun j => e j.val (i j),fun j => (w j).1,fun j =>
    Nat.le_of_lt_succ (c.cap _ _),?_⟩
  intro x y eq le
  exact (w x).2 y.val (eq.symm ▸ le)

theorem Packing.binary :
    Nonempty (Packing L I 1) ↔ ∃ c : Point L → I, Function.Injective c := by
  constructor
  · rintro ⟨p⟩
    refine ⟨p.pin,?_⟩
    intro x y eq
    have le : ∀ a b, p.mark a ≤ p.mark b :=
      fun a b => Nat.le_trans (p.bound a) (p.pos b)
    exact Subtype.ext (L.anti (p.chain x y eq (le _ _)) (p.chain y x eq.symm (le _ _)))
  rintro ⟨c,inj⟩
  exact ⟨c,fun _ => 1,fun _ => Nat.zero_lt_one,fun _ => Nat.le_refl _,
    fun x y h _ => inj h ▸ L.refl _⟩

end Pinwheel.Collective.Future
