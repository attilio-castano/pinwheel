import Pinwheel.Collective.FutureOrder

/-! A boundary is the forced comparison at a join-irreducible.
Every failed order test exposes one such comparison. -/
namespace Pinwheel.Collective.Future

open Classical Pooling
variable {A I : Type} {n k : Nat}
variable {L : Order A} {a b x y z : A} {f : A → Prop}

structure Boundary (L : Order A) (j p : A) : Prop where
  lower : L.le p j
  ne : p ≠ j
  greatest : ∀ z, L.le z j → z ≠ j → L.le z p

def Irred (L : Order A) (j : A) := ∃ p, Boundary L j p

def Separates (L : Order A) (f : A → Prop) :=
  ∀ x y, (∀ z, f (L.meet x z) ↔ f (L.meet y z)) → x = y

def Flips (L : Order A) (f : A → Prop) :=
  ∀ j p, Boundary L j p → f j ≠ f p

variable {j p r : A}

theorem expose (fail : ¬L.le x y) :
    ∃ j, L.le j x ∧ ¬L.le j y ∧ Boundary L j (L.meet j y) := by
  obtain ⟨j,⟨left,no⟩,min⟩ := L.minimal (fun a => L.le a x ∧ ¬L.le a y)
    ⟨x,L.refl _,fail⟩
  refine ⟨j,left,no,L.left _ _,?_,?_⟩
  · exact fun eq => no (eq ▸ L.right j y)
  intro z le ne
  exact L.glb.mpr ⟨le,byContradiction (fun h => ne (min z ⟨L.trans le left,h⟩ le))⟩

theorem Flips.below (flip : Flips L f)
    (same : ∀ z, f (L.meet x z) ↔ f (L.meet y z)) : L.le x y := by
  apply byContradiction
  intro fail
  obtain ⟨j,low,_,edge⟩ := expose fail
  have yes := propext (same j)
  rw [L.swap x j,L.absorb low,L.swap y j] at yes
  exact flip _ _ edge yes

theorem Flips.separates (flip : Flips L f) : Separates L f := by
  exact fun _ _ h => L.anti (flip.below h) (flip.below fun z => (h z).symm)

theorem Boundary.unique (e : Boundary L j p) (d : Boundary L j r) : p = r := by
  exact L.anti (d.greatest _ e.lower e.ne) (e.greatest _ d.lower d.ne)

theorem Boundary.collapse (e : Boundary L j p) (off : ¬L.le j x) :
    L.meet j x = L.meet p x := by
  have ne : L.meet j x ≠ j := fun eq => off (eq ▸ L.right j x)
  exact L.anti (L.glb.mpr ⟨e.greatest _ (L.left _ _) ne,L.right _ _⟩)
    (L.glb.mpr ⟨L.trans (L.left _ _) e.lower,L.right _ _⟩)

theorem Separates.flips (sep : Separates L f) : Flips L f := by
  intro j p edge eq
  apply edge.ne
  apply sep
  intro x
  by_cases on : L.le j x
  · rw [L.absorb on,L.absorb (L.trans edge.lower on),eq]
  rw [edge.collapse on]

theorem criterion : Separates L f ↔ Flips L f := by
  exact ⟨Separates.flips,Flips.separates⟩

theorem Separates.reduced (sep : Separates L f) : Reduced L.le L.meet f := by
  exact ⟨L.refl,L.trans,L.anti,L.glb,sep⟩

theorem Separates.decoded (sep : Separates L f) (I : Type) (levels : Nat) :
    (∃ e : A → I → Nat, Levels e levels ∧ Enough e L.le f) ↔
      ∃ d : A → I → Nat, Levels d levels ∧ Embeds d L.le := by
  exact cost sep.reduced I levels

end Pinwheel.Collective.Future
