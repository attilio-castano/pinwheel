import Pinwheel.Collective.RectangleRows

/-! Integer interpolation. The two comparison weights are 7 and 5 since 7² ≤ 2·5². -/
namespace Pinwheel.Collective.Rectangle

variable {n m a b c d k p N X T : Nat} {xs ys : List Nat} {ls : List (List Box)}
variable {S F q r : Nat}

theorem weighted (h : q+p = m) (a : 0 < m) :
    m^m * (7^q * 5^p) ≤ (7*q+5*p)^m := by
  let xs := List.replicate q 7 ++ List.replicate p 5
  have v : xs.length = m := by simp [xs,h]
  have s : xs.sum = 7*q+5*p := by
    unfold xs
    rw [List.sum_append,copies.1,copies.1,Nat.mul_comm q,Nat.mul_comm p]
  have b := amgm v (by omega)
  rw [s] at b
  simpa only [xs,List.prod_append,copies.2] using b

theorem short : (7^p)^2 ≤ 2^p*(5^p)^2 := by
  rw [←Nat.pow_mul,Nat.mul_comm, Nat.pow_mul,←Nat.pow_mul 5,Nat.mul_comm p,Nat.pow_mul,
    ←Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem ratioStep (h : a*(b*c) ≤ S) (e : d^2 ≤ r*c^2) : (a*(b*d))^2 ≤ r*S^2 := by
  calc
    _ = (a*b)^2*d^2 := by grind
    _ ≤ (a*b)^2*(r*c^2) := Nat.mul_le_mul_left _ e
    _ = r*(a*(b*c))^2 := by grind
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)

theorem correction (h : q+p = m) (a : 0 < m) :
    ((7*m)^m)^2 ≤ 2^p*((7*q+5*p)^m)^2 := by
  rw [Nat.mul_comm 7 m,Nat.mul_pow]
  have v : 7^m = 7^q*7^p := by rw [←Nat.pow_add,h]
  rw [v]
  exact ratioStep (weighted h a) short

theorem root (h : a^m ≤ b^m) (z : 0 < m) : a ≤ b := by
  exact Nat.le_of_not_lt fun l => Nat.not_lt.mpr h (Nat.pow_lt_pow_left l (by omega))

theorem interpolation (h : q+p = m) (v : 0 < m) (c : m^m * 2^(k*m+p) ≤ S^m) :
    m*2^k*(7*m)^2 ≤ S*(7*q+5*p)^2 := by
  have e := correction h v
  rw [Nat.pow_add,Nat.pow_mul] at c
  have w := Nat.mul_le_mul_left (m^m * (2^k)^m) e
  have r := Nat.mul_le_mul_right (((7*q+5*p)^m)^2) c
  apply root (m:=m) _ v
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow S,←Nat.pow_mul (7*m),Nat.mul_comm 2 m,
    Nat.pow_mul (7*m),←Nat.pow_mul (7*q+5*p),Nat.mul_comm 2 m,Nat.pow_mul (7*q+5*p)]
  grind

end Pinwheel.Collective.Rectangle
