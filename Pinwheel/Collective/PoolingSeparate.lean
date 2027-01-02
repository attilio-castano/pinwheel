import Pinwheel.Collective.PoolingPlan

/-! Distinguish any two reduced private tables by adding just one
opponent. A test fixes one requirement, keeping other windows live. -/
namespace Pinwheel.Collective.Pooling

open Classical

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}

def Same (x y : Plan n k m) := ∀ z, accepts (common x z) ↔ accepts (common y z)

def track (x : Plan n k m) (i : Fin n) (b : Fin k) : Demand n k :=
  fun j c => x.ask j c ∧ (j = i → c = b)

theorem onTrack (req : x.ask i b) : Active (track x i b) := by
  intro j
  by_cases eq : j = i
  · subst j; exact ⟨b,req,fun _ => rfl⟩
  obtain ⟨c,on⟩ := x.live req j
  exact ⟨c,on,fun yes => False.elim (eq yes)⟩

theorem Same.ask (same : Same x y) : ∀ i b, x.ask i b → y.ask i b := by
  intro i b req
  apply byContradiction
  intro off
  have yes : accepts (common y (tidy (track x i b) (fun _ _ _ => False))) := by
    apply (against _ _ _).mpr
    refine ⟨i,?_⟩
    rintro c ⟨on,_,atI⟩
    exact False.elim (off ((atI rfl) ▸ on))
  obtain ⟨j,no⟩ := (against _ _ _).mp ((same _).mpr yes)
  obtain ⟨c,has⟩ := onTrack req j
  obtain ⟨_,_,fail⟩ := no c ⟨has.1,has⟩
  exact fail

theorem Same.incl (same : Same x y) : Pooling.incl x y := by
  refine ⟨same.ask,?_⟩
  intro i b a ok
  have req := x.includes ok
  let flag : Offers n k m := fun j c d => j = i ∧ c = b ∧ d = a
  have yes : accepts (common x (tidy (track x i b) flag)) := by
    apply (against _ _ _).mpr
    refine ⟨i,?_⟩
    rintro c ⟨_,_,atI⟩
    have := atI rfl
    subst c
    exact ⟨a,ok,rfl,rfl,rfl⟩
  obtain ⟨j,no⟩ := (against _ _ _).mp ((same _).mp yes)
  obtain ⟨c,has⟩ := onTrack req j
  obtain ⟨o,hit,rfl,rfl,rfl⟩ := no c ⟨same.ask _ _ has.1,has⟩
  exact hit

theorem reduced : Reduced (incl (n := n) (k := k) (m := m)) common accepts := by
  refine ⟨incl.refl,fun h j => h.trans j,fun h j => h.anti j,common.glb,?_⟩
  intro x y same
  exact incl.anti (Same.incl same) (Same.incl (fun z => (same z).symm))

end Pinwheel.Collective.Pooling
