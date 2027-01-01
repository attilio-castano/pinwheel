import Pinwheel.Collective.RectangleRatio

/-! An integral constant factor, including the worst fractional block. No logarithm approximation. -/
namespace Pinwheel.Collective.Rectangle

variable {n m a b c d k p N X T : Nat} {xs ys : List Nat} {ls : List (List Box)}
variable {S F q r : Nat}

theorem three (a b : Nat) (p : 0 < a) : 27*(a*(b*b)) ≤ (a+2*b)^3 := by
  have h : [a,b,b].length = 3 := rfl
  have v := amgm h (by simp; omega)
  simpa [Nat.two_mul] using v

theorem cubic (h : q+p = m) (a : 0 < m) :
    (207*m+192*p)*(7*q+5*p)^2 ≤ 224*m*(7*m)^2 := by
  have e := three (207*m+192*p) (48*(7*q+5*p)) (by omega)
  rw [show 207*m+192*p+2*(48*(7*q+5*p)) = 879*m by omega] at e
  have b : 0 ≤ m*m*m := Nat.zero_le _
  grind

theorem compare (h : q+p = m) (a : 0 < m) (u : 32 ≤ X)
    (w : m*X*(7*m)^2 ≤ (3*m+6*T)*(7*q+5*p)^2) :
    (m+p)*X ≤ 7*T+m := by
  apply Nat.le_of_not_lt
  intro v
  have b := Nat.mul_le_mul_left m u
  have c : 224*(3*m+6*T) < X*(207*m+192*p) := by grind
  have e : 0 < (7*q+5*p)^2 := Nat.pow_pos (by omega)
  have f := Nat.mul_lt_mul_of_pos_right c e
  have g := Nat.mul_le_mul_left X (cubic h a)
  grind

theorem small (d : 1 ≤ k) (e : k < 5) (h : p ≤ m) :
    (m+p)*2^k ≤ 7*(k*m+p)+m := by
  have u : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases u with rfl|rfl|rfl|rfl <;> simp <;> omega

theorem seven (e : Correct (k*m+p) ls) (l : ls.length = m) (v : 0 < m)
    (a : p ≤ m) (u : 1 ≤ k) : (m+p)*2^k - m ≤ 7*offers ls := by
  have t := lengthBound e
  by_cases h : k < 5
  · have y := small u h a
    omega
  have b : 32 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ k)
  have c : m-p+p = m := by omega
  have w := interpolation c v (time e l v)
  have g := compare c v b w
  omega

end Pinwheel.Collective.Rectangle
