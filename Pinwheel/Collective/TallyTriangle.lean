import Pinwheel.Collective.TallyFaces
import Pinwheel.Collective.TallyRead

/-! Exact capacity of four additive integer prices in a triangle. -/
namespace Pinwheel.Collective.Tally

open Histogram

variable {x y u v w : Four} {a b c d e f i j k l m n p q r s g : Int}

theorem Full.envelope (r : Full n x y) (size : 2 ≤ n) (fit : d ≤ n)
    (hb : small (n*n-d) (det x y)) (ha : small (n*n-d) (det (Tally.inside x) (Tally.inside y)))
    (ba : small (n*n-d) (det (Tally.outside x) (Tally.outside y))) : mass (minor x y) ≤ n*n-d := by
  obtain ⟨h,b,a,z⟩ := r.faces size
  apply smallMass (relation x y).1 (relax fit h) (relax fit b) (relax fit a) (relax fit z)
  · have eq : (minor x y).h+(minor x y).b = -det x y := by rw [sumHB]; unfold det; grind
    rwa [eq,smallNeg]
  · rw [sumHA]
    exact ha
  rw [sumBA]
  exact ba

theorem upper (size : 2 ≤ n) (fit : d ≤ n) (r : Region n x y)
    (cost : Full n x y → mass (minor x y) ≤ n*n-d) (ok : Unique x y g) : g < n*n-d := by
  apply Classical.byContradiction
  intro no
  have bound : n*(n-1) ≤ g := by rw [Int.mul_sub,Int.mul_one]; omega
  have room : n ≤ g := Int.le_trans (by
    have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ n-1) (by omega : 0 ≤ n)
    omega) bound
  have below := cost (primitive size bound r ok)
  exact r.nonzero (by omega) room ok (ok.sharp _ (relation x y) (by omega))

theorem Least.bound (h : Least n d) (r : Region n x y) (ok : Unique x y g) : g < n*n-d := by
  have := h.size
  have := h.hi
  apply upper (by omega) (by omega) r _ ok
  intro t
  exact t.envelope (by omega) (by omega) (t.pairs h) (t.inside.pairs h) (t.outside.pairs h)

def reflect (n : Int) (y : Four) : Four := ⟨n-y.h,n-y.b,n-y.a,n-y.z⟩

theorem reflectDot (n : Int) (y v : Four) : dot (reflect n y) v = n*total v - dot y v := by
  dsimp [reflect,dot,total]
  grind

theorem reflected (n : Int) : Unique x (reflect n y) g ↔ Unique x y g := by
  constructor <;> intro ok a b u v l r
  · apply ok _ _ u v l
    rw [reflectDot,reflectDot,u.1,v.1,r]
  rw [reflectDot,reflectDot,u.1,v.1] at r
  exact ok _ _ u v l (by omega)

theorem twoBills : Unique (x+y) y g ↔ Unique x y g := by
  have d (v : Four) : dot (x+y) v = dot x v + dot y v := by
    change (x.h+y.h)*v.h+(x.b+y.b)*v.b+(x.a+y.a)*v.a+(x.z+y.z)*v.z = _
    simp only [dot,Int.add_mul]
    omega
  constructor <;> intro ok a b u v l r
  · apply ok _ _ u v _ r
    rw [d,d,l,r]
  rw [d,d,r] at l
  exact ok _ _ u v (by omega) r

theorem Least.triangle (h : Least n d) :
    (∃ x y, Region n x y ∧ Unique x y g) ↔ g < n*n-d := by
  constructor
  · rintro ⟨x,y,r,ok⟩
    exact h.bound r ok
  intro fit
  refine ⟨longX n d,reflect n (longY n),?_,(reflected n).mpr (h.longWins fit)⟩
  have := h.lo
  have := h.hi
  simp only [Region,Point,reflect,longX,longY]
  omega

end Pinwheel.Collective.Tally
