import Pinwheel.Collective.ChoiceAlphabet
import Pinwheel.Collective.ChargeBudget

/-! A numerical certificate for padding a block with binary charges.
The Python compiler builds a raw core and inserts common identity
layers. The combinatorial bounds on the number of layers are inputs
to this lemma. -/
namespace Pinwheel.Collective.Feedback.Choice

open Rate (Word Filled realize saturated)
open Weight Palette

/-- Deleting the price layers leaves a short core. The two cases
use different numbers of layers for each guard. -/
def Limits (w : Word) (a b : Nat) :=
  (w.length ≤ 130 ∧ a ≤ 216 ∧ b ≤ 133) ∨ (w.length ≤ 923 ∧ a ≤ 107 ∧ b ≤ 98)

/-- A baseline at any one input on the low branch. The selected
extra matches in each layer are counted by i and j. Subtract the
two desired binary charges. -/
structure Estimate (w : Word) (a b n : Nat) (c e : Int) (q : Digit) : Prop where
  sizes : Limits w a b
  size : n = w.length + 53*a + 60*b
  left : ∃ i : Nat, ∃ x : Bool, i ≤ a ∧
    c = (charge false (phase q) w : Int) + 30*a + 35*b + i - x.toNat
  right : ∃ j : Nat, ∃ y : Bool, j ≤ b ∧
    e = (charge true (phase q) w : Int) + 16*a + 18*b + j - y.toNat

variable {w : Word} {a b n : Nat} {c e : Int} {q : Digit}

theorem Estimate.slack (h : Estimate w a b n c e q) :
    n ≤ 19558 ∧ (n : Int)-3*e ≤ 1935 ∧ 8*c-11*e-n ≤ 7332 ∧ 2*e-c ≤ 868 := by
  obtain ⟨cases,len,⟨i,x,hi,hc⟩,⟨j,y,hj,he⟩⟩ := h
  have lx : x.toNat ≤ 1 := by cases x <;> decide
  have ly : y.toNat ≤ 1 := by cases y <;> decide
  have a₁ := caps.1.enough q w
  have a₂ := caps.2.1.enough q w
  have b₁ := caps.2.2.1.enough q w
  have b₂ := caps.2.2.2.enough q w
  simp only [lowC, highC, lowE, Rate.top] at a₁ a₂ b₁ b₂
  unfold Limits at cases
  omega

theorem Estimate.align {l u : Word} {o : OpCode} {base : Bool → Int}
    (h : Estimate w a b l.length (base false) (base true) q)
    (order : Below l u) (left : Pays l o.low o.left base)
    (right : Pays u o.high o.right base) :
    ∃ v, Exact o 26500 15480 8180 (l++v) (u++v) := by
  have cap := h.slack
  let k := 26500-l.length
  let p := (15480-base false).toNat
  let r := (8180-base true).toNat
  have pad : Filled (realize k p r) k p r := by
    apply saturated <;> dsimp [k,p,r] <;> omega
  refine ⟨_, ?_, order.seq (Below.same _), pay_tail left pad ?_ ?_, pay_tail right pad ?_ ?_⟩
  · rw [List.length_append,pad.1]
    omega
  all_goals omega

end Pinwheel.Collective.Feedback.Choice
