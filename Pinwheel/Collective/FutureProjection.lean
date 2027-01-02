import Pinwheel.Collective.FutureAxes

/-! Realize the dual packing on a full raw alphabet by reflecting
each mark about k and taking the meet of all crossed tests. -/
namespace Pinwheel.Collective.Future

open Classical Pooling
variable {A I : Type} {n k : Nat}
variable {L : Order A} {a b x y z : A} {f : A → Prop}
variable {u v : I → Nat} {d : (I → Nat) → A}
variable {P : Packing L.dual I k}

def project (P : Packing L.dual I k) (u : I → Nat) :=
  L.inf (fun y => ∃ j : Point L.dual, j.val = y ∧ P.mark j ≤ k-u (P.pin j))

noncomputable def supply (P : Packing L.dual I k) (x : A) (i : I) :=
  k - encode P x i

theorem project.cut :
    L.le x (project P u) ↔ ∀ j, P.mark j ≤ k-u (P.pin j) → L.le x j.val := by
  rw [project,L.below]
  refine ⟨fun h j on => h _ ⟨j,rfl,on⟩,?_⟩
  rintro h _ ⟨j,rfl,on⟩
  exact h j on

theorem project.merge (P : Packing L.dual I k) (u v : I → Nat) :
    project P (combine u v) = L.meet (project P u) (project P v) := by
  have eq (a : A) : L.le a (project P (combine u v)) ↔
      L.le a (L.meet (project P u) (project P v)) := by
    rw [L.glb,cut,cut,cut]
    have hit (j : Point L.dual) :
      P.mark j ≤ k-combine u v (P.pin j) ↔
        P.mark j ≤ k-u (P.pin j) ∨ P.mark j ≤ k-v (P.pin j) := by
      unfold combine
      omega
    simp only [hit,or_imp,forall_and]
  exact L.anti ((eq _).mp (L.refl _)) ((eq _).mpr (L.refl _))

theorem supply.test (j : Point L.dual) :
    P.mark j ≤ k-supply P x (P.pin j) ↔ L.le x j.val := by
  rw [supply,Nat.sub_sub_self (peak P x _).1,encode.test]
  rfl

theorem project.supply (P : Packing L.dual I k) (x : A) :
    project P (supply P x) = x := by
  apply L.anti _ (cut.mpr fun j on => (supply.test j).mp on)
  apply byContradiction
  intro fail
  have bad : ¬L.dual.le x (project P (Future.supply P x)) := fail
  obtain ⟨a,le,no,h⟩ := expose bad
  let j : Point L.dual := ⟨a,_,h⟩
  exact no (cut.mp (L.refl _) j ((Future.supply.test j).mpr le))

theorem project.raw (P : Packing L.dual I k) : Raw L (project P) k := by
  exact ⟨fun x => ⟨Future.supply P x,fun _ => Nat.sub_le _ _,project.supply _ _⟩,
    fun u v _ _ => project.merge _ u v⟩

theorem raw (finite : FinitePins I) :
    (∃ d : (I → Nat) → A, Raw L d k) ↔ Nonempty (Packing L.dual I k) := by
  exact ⟨fun ⟨_,h⟩ => h.pack finite,fun ⟨p⟩ => ⟨_,project.raw p⟩⟩

end Pinwheel.Collective.Future
