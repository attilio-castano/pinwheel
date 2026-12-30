import Pinwheel.Collective.FormulaInput

/-! Compute an exact communication certificate with two parameters.
Use disjoint input coordinates at each binary connective. -/
namespace Pinwheel.Collective.Formula

open Classical Conversation Crossing

variable {A B X : Type} {v w : Bool} {n m : Nat}
variable {f : Query A} {g : Query B} {p : Index A} {q : Index B}

structure Count where
  default : Bool
  classes : Nat

def Count.pos (d : Count) := d.classes - (!d.default).toNat

def Count.negate (d : Count) := Count.mk (!d.default) d.classes

def Count.product (a b : Count) :=
  let s := a.default && b.default
  Count.mk s (a.pos*b.pos + (!s).toNat)

def Count.union (a b : Count) := (a.negate.product b.negate).negate

def Rated (f : Query A) (d : Count) := ∃ p, Exact f p d.default ∧ p.reps.length = d.classes

def either (f : Query A) (g : Query B) : Query (A × B) :=
  fun x y => f x.1 y.1 ∨ g x.2 y.2

def leaf : Query Bool := fun x y => x = true ∧ y = true

variable {a b : Count}

theorem atomic : Rated leaf ⟨false,2⟩ := by
  refine ⟨⟨false,id,[false,true]⟩,?_,rfl⟩
  refine ⟨fun _ _ => and_comm,by simp [leaf],fun _ _ => Iff.rfl,by decide,by decide,by decide,
    fun _ _ => rfl,?_⟩
  intro l one cols a _
  cases a
  · exact (In.toggle one (cols true)).iff (by simp [leaf])
  exact (cols true).iff (by simp [leaf])

theorem constantYes (a : A) : Rated (fun _ _ : A => True) ⟨true,1⟩ := by
  refine ⟨⟨a,fun _ => a,[a]⟩,?_,rfl⟩
  refine ⟨fun _ _ => Iff.rfl,by simp,fun _ _ => Iff.rfl,by simp,by simp,by simp,by simp,?_⟩
  intro fs one _ x hit
  simp at hit
  exact one.iff (by simp [hit])

theorem Rated.iff (u : Rated f a) {r : Query A} (eq : ∀ x y, f x y ↔ r x y) : Rated r a := by
  rwa [show r = f from funext fun x => funext fun y => propext (eq x y).symm]

theorem Rated.via (u : Rated f a) (e : X → A) (s : A → X) (h : ∀ y, e (s y) = y) :
    Rated (Formula.via f e) a := by
  obtain ⟨p,valid,eq⟩ := u
  exact ⟨p.lift e s,valid.lift _ _ h,by simp [Index.lift,eq]⟩

theorem Rated.neg (u : Rated f a) : Rated (Formula.neg f) a.negate := by
  obtain ⟨p,valid,eq⟩ := u
  exact ⟨p,valid.negate,eq⟩

theorem Rated.product (u : Rated f a) (z : Rated g b) : Rated (both f g) (a.product b) := by
  obtain ⟨p,l,h⟩ := u
  obtain ⟨q,r,k⟩ := z
  refine ⟨_,l.product r,?_⟩
  have len := (l.product r).size
  have x : (p.live a.default).length = a.pos := by unfold Count.pos; have := l.size; omega
  have y : (q.live b.default).length = b.pos := by unfold Count.pos; have := r.size; omega
  rw [pair.live,block,grid.length,x,y] at len
  exact len.symm

theorem Rated.either (u : Rated f a) (z : Rated g b) : Rated (Formula.either f g) (a.union b) := by
  apply (u.neg.product z.neg).neg.iff
  intro x y
  simp [Formula.neg,both,Formula.either]
  grind

end Pinwheel.Collective.Formula
