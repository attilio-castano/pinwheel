import Pinwheel.Collective.ColorsGap

/-! Start one adjacent pair at each position, cycling through
three masks. OR together the overlaps. Charge the two endpoints too. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}
variable {A B C P : Flag n} {α β γ ρ : Bool}

def overlay (A B : Flag n) : Flag n :=
  ⟨fun x => A.val x || B.val x, fun x y => by
    dsimp only
    rw [A.property,B.property]
    simp [Bool.or_assoc,Bool.or_left_comm]⟩

def paint : Nat → Flag n → Flag n → Flag n → Flag n → Word n
  | 0,P,_,_,_ => [P]
  | m+1,P,A,B,C => overlay P A :: paint m A B C A

def finish : Nat → Bool → Bool → Bool → Bool → Bool
  | 0,ρ,_,_,_ => ρ
  | m+1,_,α,β,γ => finish m α β γ α

def segment (m : Nat) (A B C : Flag n) := paint m (const false) A B C

theorem majorityRotate (α β γ : Bool) : majority β γ α = majority α β γ := by
  cases α <;> cases β <;> cases γ <;> decide

theorem majorityFlip (α β γ : Bool) : majority α γ β = majority α β γ := by
  cases α <;> cases β <;> cases γ <;> decide

theorem lastColor (m : Nat) (ρ α β γ : Bool) :
    finish (m+1) ρ α β γ = if m%3 = 0 then α else if m%3 = 1 then β else γ := by
  induction m generalizing ρ α β γ
  · rfl
  rename_i m ih
  rw [finish,ih]
  (repeat' (first | split | rfl | omega))

theorem painted (m : Nat) (P A B C : Flag n) : (paint m P A B C).length = m+1 := by
  induction m generalizing P A B C
  · rfl
  rename_i m ih
  simp [paint,ih]

theorem firstColor (m : Nat) (A B C : Flag n) (x : SetOf n) :
    ∃ v, read (segment (m+1) A B C) x = A.val x :: v := by
  refine ⟨read (paint m A B C A) x,?_⟩
  simp [segment,paint,overlay,const,read]

theorem coveredPaint (m : Nat) (P A B C : Flag n) (x : SetOf n)
    (yes : majority (A.val x) (B.val x) (C.val x) = true) (prev : P.val x = C.val x) :
    read (paint m P A B C) x = on m ++ [finish m (P.val x) (A.val x) (B.val x) (C.val x)] := by
  induction m generalizing P A B C
  · rfl
  rename_i m ih
  have both : (P.val x || A.val x) = true := by unfold majority at yes; grind
  change (P.val x || A.val x) :: read (paint m A B C A) x = _
  rw [both,ih _ _ _ _ ((majorityRotate _ _ _).trans yes) rfl,finish]
  simp [on,List.replicate_succ]

theorem filled (hm : 0 < m) (yes : majority (A.val x) (B.val x) (C.val x) = true) :
    read (segment m A B C) x =
    A.val x :: (on (m-1) ++ [finish m false (A.val x) (B.val x) (C.val x)]) := by
  cases m
  · omega
  rename_i m
  change (false || A.val x) :: read (paint m A B C A) x = _
  rw [Bool.false_or,coveredPaint _ _ _ _ _ _ ((majorityRotate _ _ _).trans yes) rfl]
  rfl

end Pinwheel.Collective.Colors
