import Pinwheel.Collective.FlowFourTable
import Pinwheel.Collective.FlowPhaseCost

/-! Exponential penalty for coupling the listeners to the speakers. Even
allow arbitrary end holds if membership alone must be the right permutation. -/
namespace Pinwheel.Collective.Flow.Four

open Screen Colors

variable {n : Nat} {g : List (Fin n)} {f : SetOf n → SetOf n}
  {w v : List (Cmd (Fin n))} {x : SetOf n} {b : Bool}

variable {j i : Fin n}

def realizes (g : List (Fin n)) (w : List (Cmd (Fin n))) (f : SetOf n → SetOf n) :=
  ∀ x, (view (run g (enroll x) w)).1 = f x

theorem deviation (c : Covers g) (u : Function.Injective f) (h : realizes g w f) :
    ∀ i, ∃ b, distance i f b ≤ 4*n*retirements w := by
  have e : membership g false w = f := by
    funext x
    have a := h x
    rw [model c,encoded] at a
    exact a
  rw [←e]
  exact costs c (by rwa [e])

theorem gap (c : Covers g) (e : j ≠ i) (h : realizes g w (controlled j i)) :
    2^n ≤ 8*n*retirements w := by
  have u : Function.Injective (controlled j i) := by
    intro a b k
    have t := congrArg (controlled j i) k
    rwa [reversible e,reversible e] at t
  obtain ⟨b,k⟩ := deviation c u h i
  rw [←half j i b,show 8*n*retirements w = 2*(4*n*retirements w) by rw [←Nat.mul_assoc,←Nat.mul_assoc]]
  exact Nat.mul_le_mul_left _ k

theorem fits : retirements w ≤ w.length := by
  induction w
  · exact Nat.le_refl _
  rename_i p w ih
  cases p <;> simp [retirements] <;> omega

theorem from_moves (h : ∀ x, Moves g (enroll x) (tape w) (enroll (f x))) : realizes g w f := by
  intro x
  obtain ⟨s,r,p⟩ := h x
  have a := (ordered_macro (g:=g) (s:=enroll x) (show Valid (tape w) from Core.valid)) _ decode_encode
  rw [r _ decode_encode] at a
  have m : run g (enroll x) w = enroll (f x) := by
    change (Flow.run g (enroll x) (tape w)).finish = _
    rw [←a,p]
  rw [m,encoded]

theorem separation (e : j ≠ i) :
    (fast j i).length = 8 ∧
    (∀ x, Moves (List.finRange n) (enroll x) (fast j i) (enroll (controlled j i x))) ∧
    (∃ w, ∀ x, Moves (List.finRange n) (enroll x) (tape w) (enroll (controlled j i x))) ∧
    (∀ w, (∀ x, Moves (List.finRange n) (enroll x) (tape w) (enroll (controlled j i x))) →
      2^n ≤ 8*n*(tape w).length) := by
  refine ⟨fast_cost,fun _ => direct List.mem_finRange,⟨compile (controlled j i),fun _ => universal⟩,?_⟩
  intro w h
  rw [cost]
  exact Nat.le_trans (gap List.mem_finRange e (from_moves h)) (Nat.mul_le_mul_left _ fits)

end Pinwheel.Collective.Flow.Four
