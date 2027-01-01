import Pinwheel.Collective.FlowOrder
import Pinwheel.Collective.RoundsDigits

/-! Changing every bit in place under the order rule requires the public
transcript to carry at least one bit per input, regardless of scratch space. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι : Type} {g : List ι} {s z : Pool ι}
  {w : List (Action ι)} {i : ι}
variable {n : Nat} {input : Fin (2^n) → Pool ι} {place : Fin n → ι}

def digit (x : Pair) : Fin 4 :=
  if x.left then (if x.right then 3 else 1) else (if x.right then 2 else 0)

def transcript (g : List ι) (s : Pool ι) (w : List (Action ι)) (j : Fin w.length) :=
  digit ((run g s w).words[j.val]'(by rw [size]; exact j.isLt))

theorem digit_inj : Function.Injective digit := by
  rintro ⟨x,y⟩ ⟨a,b⟩
  cases x <;> cases y <;> cases a <;> cases b <;> decide +kernel

theorem Flips.bound (p : Flips g w input place) : n ≤ 2 * w.length := by
  have e : Function.Injective (fun x => transcript g (input x) w) := by
    intro x y agree
    apply p.disclose
    dsimp only
    apply List.ext_getElem (by rw [size,size])
    intro i a _
    apply digit_inj
    exact congrFun agree ⟨i,by rwa [size] at a⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_mul]
  exact Rounds.bitCost (p:=3) _ e

end Pinwheel.Collective.Flow
