import Pinwheel.Collective.CoincidenceTime

/-! Compare with 2m balanced blocks. Integral inequalities suffice for the factor of six. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot)
variable {n k m p : Nat} {x y z : Label} {l r : List Box}
variable {b : Banks} {bs : List Banks}

variable {q X T : Nat}

theorem cubic (h : q+p = n) (a : 0 < n) :
    (87*n+80*p)*(7*q+5*p)^2 ≤ 96*n*(7*n)^2 := by
  have e := Rectangle.three (87*n+80*p) (20*(7*q+5*p)) (by omega)
  rw [show 87*n+80*p+2*(20*(7*q+5*p)) = 367*n by omega] at e
  have b : 0 ≤ n*n*n := Nat.zero_le _
  grind

theorem compare (h : q+p = n) (a : 0 < n) (u : 8 ≤ X)
    (w : n*(X*2)*(7*n)^2 ≤ (2*n+5*T)*(7*q+5*p)^2) :
    2*(n+p)*X ≤ 6*T+n := by
  apply Nat.le_of_not_lt
  intro v
  have b := Nat.mul_le_mul_left n u
  have c : 48*(2*n+5*T) < X*(87*n+80*p) := by grind
  have e : 0 < (7*q+5*p)^2 := Nat.pow_pos (by omega)
  have f := Nat.mul_lt_mul_of_pos_right c e
  have g := Nat.mul_le_mul_left X (cubic h a)
  grind

theorem six (h : Solves (k*(2*m)+p) bs) (l : bs.length = m) (v : 0 < m)
    (a : p ≤ 2*m) (u : 1 ≤ k) : 2*(2*m+p)*2^k ≤ 6*pay bs + 2*m := by
  have t := linear h
  by_cases e : k < 3
  · have c : k = 1 ∨ k = 2 := by omega
    rcases c with rfl|rfl <;> simp <;> omega
  have b : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)
  have y : 2*m-p+p = 2*m := by omega
  have w := Rectangle.interpolation y (by omega) (splitTime h l v)
  rw [Nat.pow_succ,show 4*m = 2*(2*m) by omega] at w
  exact compare y (by omega) b w

end Pinwheel.Collective.Coincidence
