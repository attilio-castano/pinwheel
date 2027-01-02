import Pinwheel.Collective.RotationLimit

/-! Every collection of one-hop links without a two-hop path
has a sparse single-round context. -/
namespace Pinwheel.Collective.Rotation

open Concept Classical

variable {V M G : Type} {h j k n s b : Nat}
open Meeting
variable {p : Nat} {x : Subset (Fin n)} {v w : Fin n} {i : Fin s}

def column (a : V → V → Prop) : Context V V :=
  fun x y => x = y ∨ a x y

def image (a : V → V → Prop) (x : Subset V) (v : V) := x v ∨ ∃ w, a w v ∧ x w

def Separate (a : V → V → Prop) := ∀ x y z, a x y → a y z → False

theorem oneHop {a : V → V → Prop} (ok : Separate a) (x : Subset V) :
    close (column a) x = image a x := by
  funext v; apply propext; constructor
  · intro goal; obtain ⟨w,present,same|edge⟩ := goal v (Or.inl rfl)
    · exact Or.inl (same ▸ present)
    exact Or.inr ⟨_,edge,present⟩
  rintro (on|⟨w,edge,yes⟩)
  · exact close.grows _ _ v on
  intro z link; rcases link with rfl|over
  · exact ⟨_,yes,Or.inr edge⟩
  exact False.elim (ok w v z edge over)

theorem circle (large : 3 ≤ n) : Cycles (addr (n := n) 1) := by
  have no : ∀ (k : Nat), 0 < k → k < n → ∀ v : Fin n, addr k v ≠ v := by
    intro k pos lt v eq
    have same : (k+v.val)%n = (0+v.val)%n := by
      rw [Nat.zero_add,Nat.mod_eq_of_lt v.isLt,Nat.add_comm]; exact congrArg Fin.val eq
    have diff := Meeting.strip v.val same; rw [Nat.mod_eq_of_lt lt,Nat.zero_mod] at diff; omega
  refine ⟨addr.inj 1,no 1 (by omega) (by omega),?_⟩
  intro v; rw [addr.add]; exact no _ (by omega) (by omega) _

theorem consecutive (v : Fin n) (pos : 0 < (addr 1 v).val) : (addr 1 v).val = v.val+1 := by
  change 0 < (v.val+1)%n at pos
  have lt : v.val+1 < n := by
    have diff : v.val+1 ≠ n := fun eq => by rw [eq,Nat.mod_self] at pos; omega
    omega
  exact Nat.mod_eq_of_lt lt

end Pinwheel.Collective.Rotation
