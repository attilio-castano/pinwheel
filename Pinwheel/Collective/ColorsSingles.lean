import Pinwheel.Collective.ColorsCharge

/-! Two masks take Kd starts minus one. Three take Kd starts plus one
when Kd is divisible by three. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}
variable {A B C P : Flag n} {α β γ ρ : Bool}

def dual (k d : Nat) (a b : SetOf n) :=
  bridge ((k+1)*d-1) (gate a) (gate b) (const false)

def triple (k d : Nat) (A B C : Flag n) :=
  bridge ((k+1)*d+1) A B C

def vote (A B C : Flag n) (x : SetOf n) := majority (A.val x) (B.val x) (C.val x)

theorem endsOn (m : Nat) : true :: (on m ++ [true]) = on (m+2) := by
  rw [show m+2 = 1+m+1 by omega,joinOn,joinOn]
  rfl

theorem enough (hk : 3 ≤ k) (hd : 0 < d) : 4 ≤ (k+1)*d := by
  have := Nat.mul_le_mul_left (k+1) hd
  omega

theorem dualRule (hk : 3 ≤ k) (hd : 0 < d) (a b : SetOf n) :
    (dual k d a b).length = (k+1)*d ∧
    Delivers k d (fun x => outside a x && outside b x) (dual k d a b) := by
  have size := enough hk hd
  unfold dual
  refine ⟨by rw [bridgeLength]; omega,fun x => ?_⟩
  have eq : majority ((gate a).val x) ((gate b).val x) ((const false).val x) =
      (outside a x && outside b x) := by simp [majority,gate,const]
  dsimp only
  by_cases c : (outside a x && outside b x) = false
  · rw [if_neg (Bool.eq_false_iff.mp c)]
    exact bridgeLow hk (m := (k+1)*d-1) (by omega) (eq.trans c) (readyEnd hk _)
  replace c : (outside a x && outside b x) = true := by grind
  rw [if_pos c]
  obtain ⟨p,q⟩ := Bool.and_eq_true _ _ |>.mp c
  rw [bridgeHigh (by omega) (eq.trans c)]
  change Charged k d ((outside a x :: (on ((k+1)*d-1-1) ++
    [endpoint ((k+1)*d-1) (outside a x) (outside b x)])) ++ [false])
  rw [p,q,show endpoint ((k+1)*d-1) true true = true by simp [endpoint],endsOn,
    show (k+1)*d-1-1+2 = (k+1)*d by omega]
  exact (whole hk d).endMiss hk

theorem tripleRule (hk : 3 ≤ k) (div : ((k+1)*d)%3 = 0) (A B C : Flag n) :
    (triple k d A B C).length = (k+1)*d+2 ∧
    Delivers k d (vote A B C) (triple k d A B C) := by
  unfold triple
  refine ⟨bridgeLength _ _ _ _,fun x => ?_⟩
  by_cases yes : vote A B C x = true
  · rw [if_pos yes,bridgeHigh (by omega) (show majority (A.val x) (B.val x) (C.val x) = true from yes)]
    rw [endpoint,if_pos (show ((k+1)*d+1)%3 = 1 by omega),Nat.add_sub_cancel]
    cases bit : A.val x
    · exact (((whole hk d).endMiss hk).endMiss hk).miss hk
    rw [endsOn]
    exact twoMore hk d
  rw [if_neg yes]
  exact bridgeLow hk (m := (k+1)*d+1) (by omega)
    (show majority (A.val x) (B.val x) (C.val x) = false from Bool.eq_false_iff.mpr yes)
    (readyEnd hk _)

end Pinwheel.Collective.Colors
