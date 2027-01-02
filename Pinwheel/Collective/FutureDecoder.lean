import Pinwheel.Collective.FuturePartial

/-! For an order embedding, a word is admissible if the points under
it form a principal ideal. This condition is stable under minimum. -/
namespace Pinwheel.Collective.Future

open Classical Pooling
variable {A I : Type} {n k : Nat}
variable {L : Order A} {a b x y z : A} {f : A → Prop}
variable {u v : I → Nat} {d : (I → Nat) → A}

def Lists (L : Order A) (e : A → I → Nat) (u : I → Nat) (x : A) :=
  ∀ y, (∀ i, e y i ≤ u i) ↔ L.le y x

def accepts (L : Order A) (e : A → I → Nat) (k : Nat) (u : I → Nat) :=
  Legal k u ∧ ∃ x, Lists L e u x

def unpack (L : Order A) (e : A → I → Nat) (u : I → Nat) :=
  L.sup fun y => ∀ i, e y i ≤ u i

variable {e : A → I → Nat}

theorem Lists.value (code : Lists L e u x) : unpack L e u = x := by
  have le : L.le (unpack L e u) x := L.above.mpr (fun y h => (code y).mp h)
  exact L.anti le (L.above.mp (L.refl (unpack L e u)) _ ((code x).mpr (L.refl _)))

theorem Lists.meet (a : Lists L e u x) (b : Lists L e v y) :
    Lists L e (combine u v) (L.meet x y) := by
  intro z
  simp only [L.glb,combine,Nat.le_min,forall_and,a z,b z]

theorem allowed (fit : Levels e (k+1)) (emb : Embeds e L.le) :
    Partial L (unpack L e) (accepts L e k) k := by
  refine ⟨fun _ ok => ok.1,?_,?_⟩
  · intro x
    have code : Lists L e (e x) x := fun y => (emb y x).symm
    exact ⟨e x,⟨fun i => Nat.le_of_lt_succ (fit _ i),x,code⟩,code.value⟩
  rintro u v ⟨h,x,a⟩ ⟨_,y,b⟩
  refine ⟨⟨h.combine _,_,a.meet b⟩,?_⟩
  rw [a.value,b.value,(a.meet b).value]

theorem restricted (finite : FinitePins I) :
    (∃ d : (I → Nat) → A, ∃ allow, Partial L d allow k) ↔
      ∃ e : A → I → Nat, Levels e (k+1) ∧ Embeds e L.le := by
  exact ⟨fun ⟨_,_,h⟩ => h.embed finite,fun ⟨_,s,e⟩ => ⟨_,_,allowed s e⟩⟩

theorem Separates.restrict (sep : Separates L f) (finite : FinitePins I) :
    (∃ d : (I → Nat) → A, ∃ allow, Partial L d allow k) ↔
      ∃ e : A → I → Nat, Levels e (k+1) ∧ Enough e L.le f := by
  rw [restricted finite,sep.decoded]

end Pinwheel.Collective.Future
