import Pinwheel.Collective.RectangleBound

/-! The arithmetic and geometric mean inequality on lists with a power of two entries. -/
namespace Pinwheel.Collective.Rectangle

variable {n m a b c d k p N X T : Nat} {xs ys : List Nat} {ls : List (List Box)}

theorem twice : 2*a*(2*b) ≤ (a+b)*(a+b) := by
  have h := Int.sq_nonneg ((a : Int)-b)
  grind

theorem pairMean (l : n^n*a ≤ c^n) (r : n^n*b ≤ d^n) :
    (2*n)^(2*n)*(a*b) ≤ (c+d)^(2*n) := by
  have h := Nat.mul_le_mul l r
  have q := Nat.mul_le_mul_left (2^n * 2^n) h
  have p := Nat.pow_le_pow_left (twice (a:=c) (b:=d)) n
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at p
  rw [Nat.two_mul, Nat.pow_add (n+n),Nat.pow_add (c+d),←Nat.two_mul n,Nat.mul_pow]
  grind

theorem powerMean (u : xs.length = 2^n) :
    (2^n)^(2^n)*xs.prod ≤ xs.sum^(2^n) := by
  induction n generalizing xs
  · cases xs
    · simp at u
    rename_i x xs
    simp at u
    subst xs
    simp
  rename_i n ih
  rw [Nat.pow_succ,Nat.mul_comm (2^n) 2] at u ⊢
  have a : (xs.take (2^n)).length = 2^n := by rw [List.length_take,u]; omega
  have b : (xs.drop (2^n)).length = 2^n := by rw [List.length_drop,u]; omega
  rw [←List.take_append_drop (2^n) xs,List.sum_append,List.prod_append]
  exact pairMean (ih a) (ih b)

end Pinwheel.Collective.Rectangle
