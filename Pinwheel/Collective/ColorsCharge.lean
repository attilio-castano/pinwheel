import Pinwheel.Collective.ColorsSegment

/-! Close with one miss. Concatenating closed programs preserves both
permutation and exact turn accounting. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}
variable {A B C P : Flag n} {α β γ ρ : Bool}

def Charged (k d : Nat) (u : List Bool) :=
  Returns k u ∧ laps k 0 u = d

def Delivers (k d : Nat) (F : SetOf n → Bool) (w : Word n) :=
  ∀ x, Charged k (if F x then d else 0) (read w x ++ [false])

theorem Delivers.premium (h : Delivers k d F w) : Premium k d F := by
  refine ⟨w++[const false],0,fun x => ?_⟩
  rw [seq]
  change Returns k (read w x ++ [false]) ∧ _
  refine ⟨(h x).1,?_⟩
  change (if F x then (d : Int) else 0) = 0 + (laps k 0 (read w x ++ [false]) : Int)
  rw [(h x).2]
  cases F x <;> simp

theorem Charged.join (a : Charged k d (u++[false])) (b : Charged k m v) :
    Charged k (d+m) (u++[false]++v) := by
  refine ⟨a.1.seq b.1,?_⟩
  rw [apart,← closeLaps k u,a.2,b.2]

theorem Charged.miss (hk : 3 ≤ k) (a : Charged k d u) : Charged k d (false::u) := by
  exact ⟨(rotates hk).seq a.1,by simp [laps,a.2]⟩

theorem Charged.endMiss (hk : 3 ≤ k) (a : Charged k d u) : Charged k d (u++[false]) := by
  exact ⟨a.1.seq (rotates hk),(closeLaps _ _).trans a.2⟩

theorem whole (hk : 3 ≤ k) (d : Nat) : Charged k d (on ((k+1)*d)) := by
  exact ⟨multiples hk d,by rw [allLaps,Nat.mul_div_cancel_left _ (by omega)]⟩

theorem twoMore (hk : 3 ≤ k) (d : Nat) : Charged k d (on ((k+1)*d+2) ++ [false]) := by
  refine ⟨?_,?_⟩
  · rw [joinOn,List.append_assoc]
    exact (multiples hk d).seq (swap_returns hk)
  rw [closeLaps,allLaps,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega)]
  rw [Nat.div_eq_of_lt (by omega),Nat.zero_add]

end Pinwheel.Collective.Colors
