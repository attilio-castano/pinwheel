import Pinwheel.Collective.PoolingEmbed

/-! Finite lattices. An enumeration with repeats is fine. Use arbitrary
infima, including that of the empty population. -/
namespace Pinwheel.Collective.Future

open Classical Pooling
variable {A I : Type} {n k : Nat}

structure Order (A : Type) where
  le : A → A → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  anti : ∀ {a b}, le a b → le b a → a = b
  inf : (A → Prop) → A
  law : ∀ p, Inf le p (inf p)
  elems : List A
  all : ∀ a, a ∈ elems

variable {L : Order A} {a b x y z : A} {p : A → Prop}

def Order.meet (L : Order A) (a b : A) :=
  L.inf (fun x => x = a ∨ x = b)

def Order.sup (L : Order A) (p : A → Prop) :=
  L.inf (fun x => ∀ a, p a → L.le a x)

theorem Order.lower (L : Order A) {p : A → Prop} {a : A} (h : p a) :
    L.le (L.inf p) a := by
  exact (L.law p).1 _ h

theorem Order.below (L : Order A) {p : A → Prop} {a : A} :
    L.le a (L.inf p) ↔ ∀ x, p x → L.le a x := by
  exact ⟨fun on x h => L.trans on (L.lower h),(L.law p).2 a⟩

theorem Order.above (L : Order A) {p : A → Prop} {a : A} :
    L.le (L.sup p) a ↔ ∀ x, p x → L.le x a := by
  constructor
  · intro le x h
    exact L.trans (L.below.mpr fun _ yes => yes x h) le
  exact L.lower (p := fun y => ∀ x, p x → L.le x y)

theorem Order.glb (L : Order A) {x a b : A} :
    L.le x (L.meet a b) ↔ L.le x a ∧ L.le x b := by
  simp [meet,L.below,or_imp,forall_and]

theorem Order.left (L : Order A) (a b : A) : L.le (L.meet a b) a := by
  exact (L.glb.mp (L.refl _)).1

theorem Order.right (L : Order A) (a b : A) : L.le (L.meet a b) b := by
  exact (L.glb.mp (L.refl _)).2

theorem Order.absorb (L : Order A) {a b : A} (h : L.le a b) : L.meet a b = a := by
  exact L.anti (L.left _ _) (L.glb.mpr ⟨L.refl _,h⟩)

theorem Order.swap (L : Order A) (a b : A) : L.meet a b = L.meet b a := by
  apply L.anti <;> exact L.glb.mpr ⟨L.right _ _,L.left _ _⟩

def Order.dual (L : Order A) : Order A where
  le a b := L.le b a
  refl := L.refl
  trans h g := L.trans g h
  anti h g := L.anti g h
  inf := L.sup
  law _ := ⟨L.above.mp (L.refl _),fun _ => L.above.mpr⟩
  elems := L.elems
  all := L.all

noncomputable def Order.down (L : Order A) (a : A) :=
  L.elems.filter fun x => decide (L.le x a)

noncomputable def Order.index (L : Order A) (a : A) := (L.down a).length

theorem Order.member (L : Order A) {x y : A} : x ∈ L.down y ↔ L.le x y := by
  simp [down,L.all]

theorem Order.index_lt (L : Order A) {x y : A} (le : L.le x y) (ne : x ≠ y) :
    L.index x < L.index y := by
  have eq : (L.down y).filter (fun a => decide (L.le a x)) = L.down x := by
    simp only [down,List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases h : L.le a x
    · simp [h,L.trans h le]
    simp [h]
  have sub : (L.down x).Sublist (L.down y) := eq ▸ List.filter_sublist
  have no : L.down x ≠ L.down y := fun e =>
    ne (L.anti le (L.member.mp (e.symm ▸ (L.member.mpr (L.refl y) : y ∈ L.down y))))
  exact Nat.lt_of_le_of_ne sub.length_le (fun h => no (sub.eq_of_length h))

theorem Order.minimal (L : Order A) (p : A → Prop) (ex : ∃ a, p a) :
    ∃ x, p x ∧ ∀ y, p y → L.le y x → y = x := by
  obtain ⟨a,on⟩ := ex
  obtain ⟨_,⟨x,yes,rfl⟩,least⟩ := leastOf (fun k => ∃ a, p a ∧ L.index a = k)
    (L.index a) ⟨a,on,rfl⟩
  refine ⟨x,yes,?_⟩
  intro y hy le
  exact byContradiction (fun ne => Nat.not_lt_of_le (least _ ⟨y,hy,rfl⟩) (L.index_lt le ne))

end Pinwheel.Collective.Future
