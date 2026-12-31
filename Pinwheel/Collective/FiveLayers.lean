import Pinwheel.Collective.FiveReserve

/-! A program of depth m has m+1 reversible tables interleaved with
m identical one-pair merges. Only the first table has to carry fees. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback

variable {n m : Nat} {x : SetOf n} {u v : Op}
variable {f g : Four} {a b : Digit} {i j : Fin 4}
variable {h j : SetOf n → Op} {fns : SetOf n → Four}
variable {costs : SetOf n → FourFee} {fees : SetOf n → Fee}

inductive Layers (fees : SetOf n → Fee) : Nat → (SetOf n → Op) → Prop
  | start {h : SetOf n → Op} : Reversible h → Program h fees → Layers fees 0 h
  | step {m : Nat} {h j : SetOf n → Op} : Layers fees m h → Program (n := n) (fun _ => merge) (fun _ => 0) →
      Reversible j → Program j (fun _ => 0) →
      Layers fees (m+1) (fun x => j x ∘ merge ∘ h x)

def Issues (m : Nat) (fns : SetOf n → Four) (costs : SetOf n → FourFee) :=
  ∃ h, Layers (fun x => reserve (costs x)) m h ∧ ∀ x, includeFour (h x) = fns x

def Fits (m : Nat) (fns : SetOf n → Four) := ∀ x, 4 ≤ rank (fns x) + m

theorem Program.quiet (left : Program h fees) (right : Program j (fun _ => 0)) :
    Program (fun x => j x ∘ h x) fees := by
  have seq := left.seq right
  have add : (fun x => fees x + (0 : Fee).via (h x)) = fees := by
    funext x
    ext s q
    simp
  rwa [add] at seq

theorem Layers.emits (l : Layers fees m h) : Program h fees := by
  induction l
  · assumption
  rename_i _ _ _ _ join _ after ih
  exact (ih.quiet join).quiet after

theorem Layers.lower (l : Layers fees m h) (x : SetOf n) :
    4 ≤ rank (includeFour (h x)) + m := by
  induction l
  · rename_i _ rev _
    rw [starts (rev x)]
    omega
  rename_i m j u _ _ rev _ ih
  change 4 ≤ rank (u x ∘ (merge ∘ includeFour (j x))) + (m+1)
  rw [rankPerm (rev x)]
  have := loseAtMostOne (includeFour (j x))
  omega

theorem Issues.enough (issued : Issues m fns costs) : Fits m fns := by
  obtain ⟨h,layers,eq⟩ := issued
  intro x
  rw [← eq]
  exact layers.lower x

theorem assemble (lib : Index.Complete 24) (fit : Fits m fns) (costs : SetOf n → FourFee) :
    Issues m fns costs := by
  induction m generalizing fns
  · obtain ⟨h,eq⟩ := Classical.axiomOfChoice
      (fun x => extendFour (f := fns x) (by simpa using fit x))
    have rev : Reversible h := fun x => (eq x).1
    exact ⟨h,.start rev (programCommon lib rev (c := 0) (fun x => balanced _ _)),
      fun x => (eq x).2⟩
  rename_i m ih
  obtain ⟨a,next⟩ := Classical.axiomOfChoice (fun x => predecessor (fit x))
  obtain ⟨j,spec⟩ := Classical.axiomOfChoice next
  obtain ⟨h,program,old⟩ := ih (fns := a) (fun x => (spec x).2.2)
  have rev : Reversible j := fun x => (spec x).1
  have step : Program j (fun _ => 0) := programCommon lib rev (c := 0) (fun _ => rfl)
  refine ⟨_,program.step (flat lib _ _) rev step,fun x => ?_⟩
  change j x ∘ merge ∘ includeFour (h x) = _
  rw [old]
  exact (spec x).2.1

theorem depthLaw (lib : Index.Complete 24) : Issues m fns costs ↔ Fits m fns := by
  exact ⟨Issues.enough,fun fit => assemble lib fit _⟩

end Pinwheel.Collective.Five
