import Pinwheel.Collective.CoincidenceWeight

/-! For m coincidence slots, the exponent in the offer lower bound becomes one over twice m. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot)
variable {n k m p : Nat} {x y z : Label} {l r : List Box}
variable {b : Banks} {bs : List Banks}

theorem time (h : Solves n bs) (l : bs.length = m) (v : 0 < m) :
    (4*m)^(2*m)*2^n ≤ (4*m+5*pay bs)^(2*m) := by
  have p : (price bs).length = m := (List.length_map ..).trans l
  have b := Rectangle.amgm p (by rw [totalPrice,l]; omega)
  rw [totalPrice,l] at b
  have w := Nat.le_trans (Nat.mul_le_mul_left _ (retained h)) weights
  rw [l] at w
  have k := Nat.le_trans (Nat.mul_le_mul_left ((m^m)^2) w)
    (by rw [←Nat.mul_pow]; exact Nat.pow_le_pow_left b 2 : _ ≤ ((4*m+5*pay bs)^m)^2)
  rw [Nat.mul_comm 2 m,Nat.pow_mul,Nat.pow_mul,Nat.mul_pow,Nat.mul_pow]
  rw [←Nat.pow_mul,Nat.mul_comm m 2,Nat.pow_mul]
  grind

theorem splitTime (h : Solves (k*(2*m)+p) bs) (l : bs.length = m) (v : 0 < m) :
    (2*m)^(2*m)*2^((k+1)*(2*m)+p) ≤ (4*m+5*pay bs)^(2*m) := by
  rw [Nat.add_mul,Nat.one_mul,Nat.add_comm (k*(2*m)),Nat.add_assoc,
    Nat.pow_add 2 (2*m),←Nat.mul_assoc,←Nat.mul_pow]
  rw [show 2*m*2 = 4*m by omega]
  exact time h l v

end Pinwheel.Collective.Coincidence
