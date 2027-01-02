import Pinwheel.Collective.FlowRaw

/-! Even with arbitrary extra sites a full direct read needs three slots.
An early distinction appearing in the last slot is still a late hold. -/
namespace Pinwheel.Collective.Flow.Readout

open Duplex
open Capture

variable {ι : Type} {g : List ι} {i : ι} {p q r : States ι}
  {u v : Action ι} {w : List (Action ι)}

structure Inputs (i : ι) (p q r : States ι) : Prop where
  four : p i = .a4
  five : q i = .a5
  late : r i = .b6
  rest : ∀ j, j ≠ i → p j = q j ∧ q j = r j

def Direct (p : States ι) := ∀ i, hold (p i) ≠ .late

def output (g : List ι) (w : List (Action ι)) (p : States ι) :=
  forget (arrive g p w)

theorem Inputs.equal (t : Inputs i p q r) : forget p = forget q := by
  funext j
  by_cases h : j = i
  · rw [h,forget,forget,t.four,t.five]; rfl
  rw [forget,forget,(t.rest j h).1]

theorem Inputs.held (t : Inputs i p q r) : vote g u q = vote g u r := by
  have h : offers u q = offers u r := by
    funext j
    by_cases a : j = i
    · rw [a,offers,offers,t.five,t.late]; rfl
    rw [offers,offers,(t.rest j a).2]
  rw [vote,vote,h]

theorem boundary (f c d : Pair) :
    hold (update .a4 f c d) = hold (update .a5 f c d) ∨ update .a5 f c d = update .b6 f c d := by
  grind [hold,update]

theorem Inputs.first (t : Inputs i p q r) :
    forget (next g u p) = forget (next g u q) ∨ next g u q = next g u r := by
  rcases boundary (vote g u q) u.keep (u.drop i) with h|h
  · left; funext j
    rw [forget,forget,next,next,same_vote t.equal]
    by_cases e : j = i
    · rwa [e,t.four,t.five]
    rw [(t.rest j e).1]
  right; funext j
  rw [next,next,←t.held]
  by_cases e : j = i
  · rwa [e,t.five,t.late]
  rw [(t.rest j e).2]

theorem direct (a : Direct (next g u p)) (b : Direct (next g u q)) (h : forget p = forget q) :
    forget (next g u p) = forget (next g u q) := by
  funext j
  have s := a j
  have z := b j
  have k := congrFun h j
  rw [next,same_vote h] at s
  rw [next] at z
  rw [forget,forget,next,next,same_vote h]
  unfold forget at k
  cases l : p j <;> cases m : q j <;> grind [hold,update]

theorem final (k : w.length ≤ 1) (a : Direct (arrive g p w)) (b : Direct (arrive g q w))
    (h : forget p = forget q) : output g w p = output g w q := by
  rcases w with _|⟨u,_|⟨v,w⟩⟩
  · exact h
  · exact direct (g:=g) (u:=u) a b h
  simp at k

theorem minimum (t : Inputs i p q r) (a : Direct (arrive g p w)) (b : Direct (arrive g q w))
    (x : output g w p ≠ output g w q) (y : output g w q ≠ output g w r) : 3 ≤ w.length := by
  cases w
  · exact (x t.equal).elim
  rename_i u w
  by_cases k : w.length ≤ 1
  · rcases t.first (g:=g) (u:=u) with h|h
    · exact (x (final (p:=next g u p) (q:=next g u q) (g:=g) k a b h)).elim
    exact (y (congrArg (output g w) h)).elim
  simp; omega

end Pinwheel.Collective.Flow.Readout
