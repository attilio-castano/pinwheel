import Pinwheel.Collective.FiveLayers

/-! Contract only on the first four starts. The fifth physical output
is still available. A common natural baseline pays for signed differences. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback

variable {n m : Nat} {x : SetOf n} {u v : Op}
variable {f g : Four} {a b : Digit} {i j : Fin 4}
variable {h j : SetOf n → Op} {fns : SetOf n → Four}
variable {costs : SetOf n → FourFee} {fees : SetOf n → Fee}

def FourProgram (fns : SetOf n → Four) (costs : SetOf n → FourFee) :=
  ∃ (w : Word n) (b : Bool → Nat), ∀ x (i : Fin 4),
    run (phase i.castSucc) (send w x) = phase (fns x i) ∧
    ∀ s, (Weight.charge s (phase i.castSucc) (send w x) : Int) =
      (b s : Int) + costs x s i

theorem Issues.output (layers : Issues m fns costs) : FourProgram fns costs := by
  obtain ⟨h,steps,eq⟩ := layers
  obtain ⟨w,b,all⟩ := positive steps.emits
  refine ⟨w,b,fun x i => ?_⟩
  rw [← eq]
  obtain ⟨out,pay⟩ := all x i.castSucc
  exact ⟨out,fun s => by rw [pay,reserved]⟩

theorem oneOutput (f : Four) : 1 ≤ rank f := by
  have sub : [f 0] ⊆ image f := by
    intro a mem
    obtain rfl := List.mem_singleton.mp mem
    exact occurs.mpr ⟨0,rfl⟩
  exact List.Nodup.length_le_of_subset (by simp) sub

theorem threeEnough (fns : SetOf n → Four) : Fits 3 fns := by
  intro x
  have := oneOutput (fns x)
  omega

theorem four (lib : Index.Complete 24) (fns : SetOf n → Four) (costs : SetOf n → FourFee) :
    FourProgram fns costs := by
  exact (assemble lib (threeEnough fns) costs).output

end Pinwheel.Collective.Five
