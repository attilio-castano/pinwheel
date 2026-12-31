import Pinwheel.Collective.FiveMaximal
import Pinwheel.Collective.ColorsWire
import Pinwheel.Collective.ChoiceLaw

/-! A two-valued total price with all five starting states distinct.
A supplied request drives a zero, hence the negation at the wire. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback Feedback.Index
open Feedback.Rate (wide total along)

variable {n : Nat} {a b c x y z : SetOf n} {f : SetOf n → Bool}
variable {u v w : Word n} {l h d : Nat}

def send (w : Word n) (x : SetOf n) := (read w x).map (!·)

def Returns (w : Word n) := ∀ x, (action (send w x) wide).Perm wide

def price (w : Word n) (x : SetOf n) := total true wide (send w x)

def Decides (w : Word n) (f : SetOf n → Bool) (l h : Nat) :=
  Returns w ∧ ∀ x, price w x = if f x then h else l

def Premium (f : SetOf n → Bool) (d : Nat) :=
  ∃ w l, Decides w f l (l+d)

theorem readSub (p : sub x y) (g : Flag n) :
    (g.val x || g.val y) = g.val y := by
  have e : unite x y = y := by
    funext i
    have h := p i
    simp [unite]
    grind
  rw [← g.property,e]

theorem subSend (p : sub x y) (w : Word n) :
    Below (send w y) (send w x) := by
  induction w
  · exact Below.same _
  rename_i g w ih
  have pair : Below [!g.val y] [!g.val x] := by
    have h := readSub p g
    refine ⟨rfl,?_⟩
    simp [mask]
    grind
  exact pair.seq ih

theorem upward (order : Choice.Ordered) (ok : Returns w) (p : sub x y) :
    price w x ≤ price w y := by
  exact order (subSend p w) (ok y) (ok x)

theorem Decides.increasing (order : Choice.Ordered) (ok : Decides w f l h)
    (rise : l < h) : Increasing f := by
  intro x y le yes
  have bound := upward order ok.1 le
  rw [ok.2,ok.2,yes] at bound
  cases q : f y
  · simp [q] at bound
    omega
  rfl

theorem seqPrice (ok : Returns u) (v : Word n) (x : SetOf n) :
    price (u++v) x = price u x + price v x := by
  have e : send (u++v) x = send u x ++ send v x := by simp [send]
  rw [price,e,along]
  exact congrArg (_ + ·) (Rate.permute _ (ok x))

theorem Returns.seq (p : Returns u) (q : Returns v) : Returns (u++v) := by
  intro x
  have e : send (u++v) x = send u x ++ send v x := by simp [send]
  rw [e,action_append]
  exact ((p x).map _).trans (q x)

theorem Decides.scale (ok : Decides w f l h) (r : Nat) :
    ∃ v, Decides v f (l*r) (h*r) := by
  induction r
  · exact ⟨[],fun _ => .refl _,fun _ => by rw [Nat.mul_zero,Nat.mul_zero,ite_self]; rfl⟩
  rename_i r ih
  obtain ⟨v,hv⟩ := ih
  refine ⟨v++w,hv.1.seq ok.1,fun x => ?_⟩
  rw [seqPrice hv.1,hv.2,ok.2,Nat.mul_succ,Nat.mul_succ]
  split <;> rfl

end Pinwheel.Collective.Five
