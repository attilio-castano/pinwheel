import Pinwheel.Collective.ChoiceAlphabet
import Pinwheel.Collective.ChargeBudget
import PinwheelWitness.Feedback
import PinwheelWitness.OrderPrice

/-! Discharge the 3,125-map library and the paired order bound. -/
namespace Pinwheel.Collective.Feedback.Choice

theorem law (f g : Op) (x y : Fee) :
    Offers f g x y ↔ (Function.Injective f → Function.Injective g → y.sum true ≤ x.sum true) :=
  characterization Index.all_maps OrderPrice.five

theorem instructionSet (ops : List OpCode) :
    (∃ n c e, ∀ a ∈ ops, HasCode a n c e) ↔ ∀ a ∈ ops, a.legal :=
  uniform Index.all_maps OrderPrice.five ops

theorem universal (f : Op) (d : Bool → Digit → Nat) (a b : Nat)
    (lo : ∀ q, d false q ≤ a) (hi : ∀ q, d true q ≤ b) :
    ∃ v : Rate.Word, v.length = 635 + 53*a + 60*b ∧ ∀ q : Digit,
      run (phase q) v = phase (f q) ∧
      Weight.charge false (phase q) v = 366 + 30*a + 35*b + d false q ∧
      Weight.charge true (phase q) v = 192 + 16*a + 18*b + d true q :=
  Palette.weighted Index.all_maps f lo hi

end Pinwheel.Collective.Feedback.Choice
