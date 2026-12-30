import Pinwheel.Collective.ProductLimit

/-! An unconditional optimum even with one listener who knows its
own input and can inspect the complete bitmap. -/
namespace Pinwheel.Collective.Triangle

set_option maxRecDepth 20000 in
set_option maxHeartbeats 25000000 in
theorem exhausted : Search.row 6 [] Search.cols = false := by
  decide +kernel

variable {k : Nat}

theorem answersIff : (∃ p q : Encoder k, ∃ d, Answers p q d) ↔ 7 ≤ k := by
  refine ⟨?_, pad⟩
  rintro ⟨_, _, _, ok⟩
  exact answerBound exhausted ok

theorem productIff : (∃ p q : Encoder k, ∃ d, Multiplies p q d) ↔ 7 ≤ k := by
  simp only [← sufficient, answersIff]

theorem oneListener {e p q : Encoder k} {d : M → BitVec k → Bool}
    (ok : ∀ a b c, d a (e a &&& p b &&& q c) = tri a b c) : 7 ≤ k := by
  exact privateBound exhausted ok

end Pinwheel.Collective.Triangle
