import Pinwheel.Collective.ColorsThree

/-! Hold an arbitrary baseline fixed and delete the turns it
already pays. This changes none of the comparisons with that baseline. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}

def based (x : SetOf n) (g : Flag n) : Flag n :=
  ⟨fun y => g.val (unite x y),fun a b => by
    rw [← g.property]
    apply congrArg g.val
    funext i
    simp [unite,Bool.or_left_comm,Bool.or_comm]⟩

def shift (w : Word n) (x : SetOf n) := w.map (based x)

def Stable (k : Nat) (w : Word n) (x : SetOf n) :=
  Returns k (read w x) ∧ turns k w x = turns k w empty

@[simp] theorem readShift (w : Word n) (x y : SetOf n) :
    read (shift w x) y = read w (unite x y) := by
  simp [shift,read,based,Function.comp_def]

@[simp] theorem atEmpty (x : SetOf n) : unite x empty = x := by
  funext i
  simp [unite,empty]

theorem noTurns (red : Trim k w t (turns k w empty)) :
    Stable k w x ↔ Quiet k (read t x) := by
  unfold Stable Quiet
  rw [red.returns,red.price x]
  change (_ ∧ turns k t x + _ = _) ↔ (_ ∧ turns k t x = 0)
  simp

theorem Together.stable (hk : 3 ≤ k) (same : Together i j l s)
    (p : Stable k w i) (q : Stable k w j) (r : Stable k w l) : Stable k w s := by
  obtain ⟨t,red,_⟩ := trim hk w
  rw [noTurns red] at p q r ⊢
  exact same.combine hk p q r

theorem turnsMore (k : Nat) (w : Word n) (x y : SetOf n) :
    turns k w x ≤ turns k w (unite x y) := by
  apply ordered_laps
  induction w
  · exact Feedback.Below.same _
  rename_i g w ih
  have bit : (g.val (unite x y) && g.val x) = g.val x := by
    rw [g.property]
    cases g.val x <;> simp
  exact Feedback.Below.seq (u := [g.val x]) (v := [g.val (unite x y)])
    ⟨rfl,by simp [Feedback.mask,bit]⟩ ih

end Pinwheel.Collective.Colors
