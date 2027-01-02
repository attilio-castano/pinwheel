import Pinwheel.Collective.CancelRadix

/-! For 64 members: one query at the receiver and a fixed-width policy at the sender. -/
namespace Pinwheel.Collective.Cancel

open Admit (edges)
open Rounds (span fact)
open Duplex (Action)
variable {r t m n : Nat} {ι : Type} {xs : List ι}

set_option exponentiation.threshold 13000 in
theorem digits64 :
    2^7940 < menus 64 ∧ menus 64 ≤ 2^7941 ∧
    2^12050 < 63^edges 64 ∧ 63^edges 64 ≤ 2^12051 := by
  decide +kernel

set_option exponentiation.threshold 13000 in
theorem floor64 (nod : xs.Nodup) (len : xs.length = 64)
    {f : List (Action ι) → Fin m → Fin 2} (d : identifies xs f) : 7941 ≤ m := by
  have a := d.lower nod (by omega)
  rw [len] at a
  exact (Nat.pow_lt_pow_iff_right (a:=2) (by decide)).mp (Nat.lt_of_lt_of_le digits64.1 a)

set_option exponentiation.threshold 13000 in
theorem ceiling64 [DecidableEq ι] (w : List (Action ι))
    (nod : xs.Nodup) (len : xs.length = 64) :
    radix w xs < 2^12051 := by
  have a := amount w nod
  rw [len] at a
  exact Nat.lt_of_lt_of_le a digits64.2.2.2

end Pinwheel.Collective.Cancel
