import Pinwheel.Collective.FiveUnmerge

/-! Extend an injection on four inputs to a permutation on five.
Extend the two integer vectors so every E total is zero. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback

variable {n m : Nat} {x : SetOf n} {u v : Op}
variable {f g : Four} {a b : Digit} {i j : Fin 4}
variable {h j : SetOf n → Op} {fns : SetOf n → Four}

abbrev FourFee := Bool → Fin 4 → Int

def includeFour (u : Op) : Four := fun i => u i.castSucc

def extendTo (f : Four) (a : Digit) : Op :=
  fun i => Fin.lastCases (motive := fun _ => Digit) a f i

def reserve (p : FourFee) : Fee :=
  ⟨fun s => Fin.lastCases (motive := fun _ => Int)
    (-(p s 0 + p s 1 + p s 2 + p s 3)) (p s)⟩

theorem fourExt (f : Four) (a : Digit) : includeFour (extendTo f a) = f := by
  funext i
  simp [includeFour,extendTo]

theorem fiveInj (bound : 4 ≤ rank f) (no : a ∉ image f) :
    Function.Injective (extendTo f a) := by
  intro i j eq
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · rfl
  · rename_i j
    simp [extendTo] at eq
    exact (unused no j eq.symm).elim
  · rename_i i
    simp [extendTo] at eq
    exact (unused no i eq).elim
  simp [extendTo] at eq
  exact congrArg Fin.castSucc (fullRank bound eq)

theorem extendFour (bound : 4 ≤ rank f) :
    ∃ u, Function.Injective u ∧ includeFour u = f := by
  obtain ⟨a,no⟩ := spare f
  exact ⟨_,fiveInj bound no,fourExt f a⟩

theorem reserved (p : FourFee) (s : Bool) (i : Fin 4) :
    reserve p s i.castSucc = p s i := by
  simp [reserve]

theorem balanced (p : FourFee) (s : Bool) : (reserve p).sum s = 0 := by
  change p s 0 + p s 1 + p s 2 + p s 3 + -(p s 0 + p s 1 + p s 2 + p s 3) = 0
  omega

theorem starts (inj : Function.Injective u) : rank (includeFour u) = 4 := by
  apply rankOfInjection
  intro i j eq
  exact Fin.ext (congrArg (@Fin.val 5) (inj eq))

end Pinwheel.Collective.Five
