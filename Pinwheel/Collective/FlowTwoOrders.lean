import Pinwheel.Collective.FlowTwoPaths
import Pinwheel.Collective.FlowSign

/-! A permutation realized by the two priority rules is close to a fixed
sign at every output bit. The result does not even require the suffix law. -/
namespace Pinwheel.Collective.Flow.Four

open Screen Colors

variable {n : Nat} {i j d : Fin n} {f h : SetOf n → SetOf n} {x y : SetOf n}
  {p q r : SetOf n → Bool} {l : List (SetOf n)} {b a : Bool}

variable {g : List (Fin n)} {w v : List (SetOf n)}

theorem sign (c : Covers g) (u : top g w everybody d = true)
    (p : Paths g w v f) : ∃ b, Pattern f d b := by
  classical
  have q := tie c u p
  refine ⟨decide (∃ i, i ≠ d ∧ ¬tied v i d),?_,?_⟩
  · intro x h j e
    obtain ⟨a,k⟩ : x j = false ∧ f x j = true := by simpa [rise] using e
    rcases p.source x h.1 with ⟨_,r⟩|r
    · simp [r,down,a] at k
    have l := side_add c q (by rw [←r]; exact h.2) a (r ▸ k)
    exact ⟨l.1,decide_eq_true l.2⟩
  intro x h y z e
  rcases p.source x h.1 with ⟨m,r⟩|r
  · obtain ⟨k,a⟩ := remains (g:=g) (w:=w) m
    have b := part a
    exact ⟨k,by grind,by simp [loss,r,down,b,a]⟩
  have t := side_pay c q (by rw [←r]; exact h.2) z (of_decide_eq_true y)
  simp [r,t] at e

theorem paths_near (c : Covers g) (u : Function.Injective f) (p : Paths g w v f) : Near f 1 := by
  by_cases h : active (everybody : SetOf n)
  · obtain ⟨d,k⟩ := remains (g:=g) (w:=w) h
    obtain ⟨_,a⟩ := sign c k p
    exact close u a
  intro i
  exact False.elim (h ⟨i,rfl⟩)

end Pinwheel.Collective.Flow.Four
