import Pinwheel.Collective.FutureEncode

/-! Requiring only the final answer still forces every marked test
when the pooled code has to be the code of the meet. -/
namespace Pinwheel.Collective.Future

open Classical Pooling
variable {A I : Type} {n k : Nat}
variable {L : Order A} {a b x y z : A} {f : A → Prop}

def Shares (L : Order A) (e : A → I → Nat) :=
  ∀ x y i, e (L.meet x y) i = min (e x i) (e y i)

variable {e : A → I → Nat}

theorem single (L : Order A) (a : A) : Inf L.le (fun b => b = a) a := by
  exact ⟨fun b eq => eq ▸ L.refl _,fun _ low => low _ rfl⟩

theorem Separates.injective (sep : Separates L f) (ok : Enough e L.le f) :
    Function.Injective e := by
  intro x y eq
  apply sep.reduced.faithful ok _ (single L x) (single L y)
  funext i t
  simp [Read,eq]

theorem Separates.code (sep : Separates L f) (ok : Enough e L.le f) (s : Shares L e) :
    Embeds e L.le := by
  intro x y
  constructor
  · intro sub i
    have eq := s x y i
    rw [L.absorb sub] at eq
    exact Nat.le_trans (Nat.le_of_eq eq) (Nat.min_le_right _ _)
  intro le
  have eq : L.meet x y = x := by
    apply sep.injective ok
    funext i
    rw [s,Nat.min_eq_left (le i)]
  exact eq ▸ L.right x y

theorem Separates.canonical (sep : Separates L f) (I : Type) (k : Nat) :
    (∃ e : A → I → Nat, Levels e (k+1) ∧ Enough e L.le f ∧ Shares L e) ↔
      Nonempty (Packing L I k) := by
  rw [← Future.canonical]
  constructor
  · rintro ⟨e,bound,ok,s⟩
    exact ⟨e,bound,sep.code ok s,s⟩
  rintro ⟨e,c⟩
  exact ⟨e,c.cap,sep.reduced.sufficient c.order,c.meet⟩

end Pinwheel.Collective.Future
