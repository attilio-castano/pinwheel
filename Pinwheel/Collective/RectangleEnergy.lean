import Pinwheel.Collective.RectangleSum

/-! A bilinear bound without divisions, real numbers or a square root. -/
namespace Pinwheel.Collective.Rectangle

variable {n m : Nat} {u v w : Label → Int} {x y : Label} {s t : Int}

theorem two : 2 * twist u v x * twist u v y ≤
    square u x * square v y + square v x * square u y := by
  have a := Int.sq_nonneg (u x * v y - v x * u y)
  unfold twist square
  grind

theorem oneSide : 2 * twist u v x * sum n (twist u v) ≤
    square u x * sum n (square v) + square v x * sum n (square u) := by
  have a := mono (n:=n) (fun y _ => two (u:=u) (v:=v) (x:=x) (y:=y))
  rw [left,add,left,left] at a
  exact a

theorem cauchy : sum n (twist u v) * sum n (twist u v) ≤
    sum n (square u) * sum n (square v) := by
  have a := mono (n:=n) (fun x _ => oneSide (u:=u) (v:=v) (x:=x) (n:=n))
  rw [right,left,add,right,right] at a
  grind

theorem affine {a c N : Int} (h : c*c ≤ N*a) (l : 0 < N) (t : Int) :
    2*t*c ≤ a+t*t*N := by
  have r := Int.sq_nonneg (t*N-c)
  apply Int.le_of_mul_le_mul_left (a:=N) _ l
  grind

theorem energy : 0 ≤ sum n (square u) := by
  have b := mono (n:=n) (fun x _ => Int.sq_nonneg (u x))
  simp only [constant,Int.mul_zero,Int.pow_succ,Int.pow_zero,Int.one_mul] at b
  exact b

end Pinwheel.Collective.Rectangle
