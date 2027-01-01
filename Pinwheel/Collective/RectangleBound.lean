import Pinwheel.Collective.RectangleMix

/-! Any static schedule for the binary inner product has a product lower bound on group sizes. -/
namespace Pinwheel.Collective.Rectangle

variable {n m : Nat} {u v w : Label → Int} {x y : Label} {s t : Int}
variable {r q : Box} {f g h : Board}
variable {f' g' : Board} {a b : Int}
variable {l : List Box} {ls : List (List Box)}

theorem clear {N C W p : Int} (l : 0 < N) (k : 0 < t) (u : N*N ≤ C)
    (v : W ≤ t*C) (w : 2*t*C ≤ W + t*t*N*p) : N ≤ t*p := by
  apply Int.le_of_mul_le_mul_left _ l
  apply Int.le_trans u
  apply Int.le_of_mul_le_mul_left _ k
  grind

theorem bound (e : Correct n ls) :
    size n ≤ 3^ls.length * complexity ls := by
  have u : mass n whole ones ≤ mass n whole (netAll ls) :=
    massMono (fun _ _ a b => (e.valid a b).1)
  have v : mass n whole (grossAll ls) ≤ mass n whole (times (3^ls.length) (netAll ls)) :=
    massMono (fun _ _ a b => (e.valid a b).2)
  rw [total] at u
  rw [massTimes] at v
  exact clear positive (Int.pow_pos (by decide)) u v (wholePrice whole (3^ls.length))

end Pinwheel.Collective.Rectangle
