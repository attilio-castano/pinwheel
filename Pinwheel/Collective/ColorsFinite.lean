import Pinwheel.Collective.ColorsCompact

/-! A complete test for programmable reversible tables. A price witness
need only fit the stated bound. The complete compiled program can be longer. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {w t : Word n} {x y : SetOf n}

def FinitePrice (k : Nat) (a : SetOf n → Int) :=
  ∃ w : Word n, w.length ≤ (k+4)*(a full - a empty).toNat ∧
    ∀ x, Returns k (read w x) ∧ a x = a empty + (turns k w x : Int)

variable {a : SetOf n → Int} {h : SetOf n → Map k} {p : SetOf n → Price k}

theorem finite (hk : 3 ≤ k) : Counts k a ↔ FinitePrice k a := by
  constructor
  · rintro ⟨v,b,all⟩
    obtain ⟨s,len,close,eq⟩ := compact (w := v) hk (fun x => (all x).1)
    have fee (x) : a x = b + (turns k v x : Int) := (all x).2
    refine ⟨s,?_,fun x => ⟨close x,?_⟩⟩
    · rwa [show (a full - a empty).toNat = turns k v full - turns k v empty by
        rw [fee,fee]; omega]
    rw [fee,fee,eq x]
    omega
  rintro ⟨w,_,ok⟩
  exact ⟨w,a empty,ok⟩

theorem decidePrices (hk : 3 ≤ k) (inj : ∀ x, Function.Injective (h x)) :
    Compiles h p ↔ FinitePrice k (amount ∘ p) := by
  rw [law hk inj,finite hk]

end Pinwheel.Collective.Colors
