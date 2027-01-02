import Pinwheel.Collective.TallyCorner

/-! Any two disjoint differences in a primitive table satisfy the missing-prime bound. -/
namespace Pinwheel.Collective.Tally

open Histogram

variable {x y u v w : Four} {a b c d e f i j k l m n p q r s g : Int}

theorem relax (h : d ≤ n) (ok : small ((n-1)*n) a) : small (n*n-d) a := by
  rw [Int.sub_mul,Int.one_mul] at ok
  unfold small at *
  omega

theorem Full.first (r : Full n x y) (h : Least n d)
    (jump : Jump n x.h x.b) : small (n*n-d) (det x y) := by
  obtain ⟨a,b,c,e⟩ := r.region
  rcases span c e with far|again|other|last
  · have neg : (x.a-x.z)*(y.h-y.b) - (x.h-x.b)*(y.a-y.z) = -det x y := by
      unfold det
      omega
    rw [← smallNeg,← neg]
    exact relax (Int.le_of_lt h.hi) (far.bound a b)
  · have := h.size
    exact False.elim (r.axis (by omega : 2 ≤ n) ⟨jump.dvd.1,jump.dvd.2,again.dvd⟩)
  · exact r.axes h jump other
  rw [← smallNeg,← detThird x y n]
  exact r.third.axes h jump last

theorem Full.pairs (r : Full n x y) (h : Least n d) : small (n*n-d) (det x y) := by
  obtain ⟨a,b,c,e⟩ := r.region
  rcases span a b with far|l|u|v
  · exact relax (Int.le_of_lt h.hi) (far.bound c e)
  · exact r.first h l
  · rw [← smallNeg,← detSwap]
    exact r.swap.first h u
  rw [← smallNeg,← detThird x y n,← smallNeg,← detSwap]
  exact r.third.swap.first h v

end Pinwheel.Collective.Tally
