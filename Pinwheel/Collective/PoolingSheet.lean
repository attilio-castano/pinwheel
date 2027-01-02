import Pinwheel.Collective.PoolingRecover

/-! Before collapsing all-waived windows, each cell has exactly
one waiver and one state per approval mask. Every sheet is
the componentwise intersection of two live inputs. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}

abbrev Sheet (n k m : Nat) := Fin n → Fin k → Option (Fin m → Prop)

noncomputable def pack (d : Demand n k) (u : Offers n k m) : Sheet n k m :=
  fun i b => if d i b then some (u i b) else none

def need (s : Sheet n k m) : Demand n k := fun i b => s i b ≠ none

def allow (s : Sheet n k m) : Offers n k m :=
  fun i b a => (s i b).getD (fun _ => False) a

def pad (s : Sheet n k m) (c : Fin k) :=
  tidy (fun i b => need s i b ∨ b = c) (allow s)

noncomputable def merge (x y : Plan n k m) :=
  pack (fun i b => x.ask i b ∧ y.ask i b) (fun i b a => x.grant i b a ∧ y.grant i b a)

variable {s : Sheet n k m} {c : Fin k}

theorem sheets (n k m : Nat) : Whole (Sheet n k m) ((2^m+1)^(n*k)) := by
  rw [Nat.mul_comm n k,Nat.pow_mul]
  exact ((optional (Whole.props.arrows m)).arrows k).arrows n

theorem allow.need (a : Fin m) (h : allow s i b a) : Pooling.need s i b := by
  intro eq
  simp [allow,eq] at h

theorem pack.split (s : Sheet n k m) : pack (need s) (allow s) = s := by
  funext i b
  unfold pack need allow
  cases s i b <;> simp

theorem pad.asks (s : Sheet n k m) (c : Fin k) :
    (pad s c).ask i b ↔ need s i b ∨ b = c := by
  exact ⟨And.right,fun h => ⟨fun _ => ⟨c,Or.inr rfl⟩,h⟩⟩

theorem pad.live (s : Sheet n k m) (c : Fin k) : Active (pad s c).ask := by
  exact fun _ => ⟨c,(asks _ _).mpr (Or.inr rfl)⟩

theorem pad.grants (s : Sheet n k m) (c : Fin k) :
    (pad s c).grant i b a ↔ allow s i b a := by
  exact ⟨fun h => h.2.2,fun yes => ⟨fun _ => ⟨c,Or.inr rfl⟩,Or.inl (allow.need a yes),yes⟩⟩

theorem pad.merge {u v : Fin k} (diff : u ≠ v) (s : Sheet n k m) :
    Pooling.merge (pad s u) (pad s v) = s := by
  unfold Pooling.merge
  conv => rhs; rw [←pack.split s]
  congr 1
  · funext i b; apply propext; rw [asks,asks]; grind
  funext i b a
  simp [grants]

end Pinwheel.Collective.Pooling
