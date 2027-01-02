import Pinwheel.Collective.FlowQuietTrain
import Pinwheel.Collective.FlowQuietQuestion

/-! The alternating source from the question compiler attains the
period bound, throughout all seven rows and all legal tap delays. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Capacity

def regular : Layout 3 36 := ⟨fun i => 9*i,rfl,by intros; omega,rfl⟩

def square (t : Nat) := decide (9 ≤ t%18)

theorem train : Train square 18 := by
  refine ⟨by decide,?_,?_⟩
  · intro t u e
    simp only [square,e]
  intro i j hi hj lt
  simp only [rise,square,decide_eq_true_eq,decide_eq_false_iff_not] at hi hj
  omega

theorem sent {t : Nat} (limit : t < 252) :
    (¬ (question 10).waveform (300+t)) ↔ square t := by
  have shape : question 10 = ⟨2,0,1⟩ := by decide +kernel
  rw [shape]
  simp only [Pattern.waveform,During,Pattern.origin,Pattern.cycles,Pattern.period,square,
    decide_eq_true_eq]
  omega

theorem achieves : aligned regular square := by
  intro j hj i hi t m
  have u := window.mp m
  simp only [During,regular,span] at u
  have d : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases d with rfl|rfl|rfl|rfl
  all_goals simp [square,show Nat.testBit 10 1 = true by decide,
    show Nat.testBit 10 2 = false by decide,show Nat.testBit 10 3 = true by decide] at u ⊢ <;> omega

end Capacity

end Pinwheel.Collective.Flow.Quiet
