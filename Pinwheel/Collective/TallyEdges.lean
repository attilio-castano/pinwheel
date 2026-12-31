import Pinwheel.Collective.TallyLeast

/-! Coordinate differences in the integer triangle.
A determinant can exceed n(n−1) only if both edges have full span. -/
namespace Pinwheel.Collective.Tally

open Histogram

variable {x y u v w : Four} {a b c d e f i j k l m n p q r s g : Int}

def Point (n a b : Int) := 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ n

def Region (n : Int) (x y : Four) :=
  Point n x.h y.h ∧ Point n x.b y.b ∧ Point n x.a y.a ∧ Point n x.z y.z

def Far (n a b : Int) := small n a ∧ small n b ∧ small n (a+b)

def det (x y : Four) := (x.h-x.b)*(y.a-y.z) - (x.a-x.z)*(y.h-y.b)

theorem Point.diff (u : Point n a b) (v : Point n c d) : Far n (a-c) (b-d) := by
  unfold Far small
  unfold Point at *
  omega

theorem Point.linear (u : Point n a b) (r s : Int) :
    min 0 (min r s)*n ≤ r*a+s*b ∧ r*a+s*b ≤ max 0 (max r s)*n := by
  obtain ⟨ha,hb,lim⟩ := u
  have lb := Int.mul_le_mul_of_nonpos_left (show min 0 (min r s) ≤ 0 by omega) lim
  have ub := Int.mul_le_mul_of_nonneg_left lim (show 0 ≤ max 0 (max r s) by omega)
  rw [Int.mul_add] at lb ub
  have := Int.mul_le_mul_of_nonneg_right (show min 0 (min r s) ≤ r by omega) ha
  have := Int.mul_le_mul_of_nonneg_right (show min 0 (min r s) ≤ s by omega) hb
  have := Int.mul_le_mul_of_nonneg_right (show r ≤ max 0 (max r s) by omega) ha
  have := Int.mul_le_mul_of_nonneg_right (show s ≤ max 0 (max r s) by omega) hb
  omega

theorem Far.bound (edge : Far k i j) (u : Point n a b) (v : Point n c d) :
    small (k*n) (i*(b-d)-(a-c)*j) := by
  have l := u.linear (-j) i
  have r := v.linear (-j) i
  have wid : max 0 (max (-j) i) - min 0 (min (-j) i) ≤ k := by
    unfold Far small at edge
    omega
  have eq : i*(b-d)-(a-c)*j = (-j*a+i*b)-(-j*c+i*d) := by grind
  have length := Int.mul_le_mul_of_nonneg_right wid (show 0 ≤ n by unfold Point at u; omega)
  rw [Int.sub_mul] at length
  unfold small
  omega

theorem areaBound (u : Point n a b) (v : Point n c d) (w : Point n e f) :
    small (n*n) (area a c e b d f) := by
  rw [show area a c e b d f = (a-e)*(d-f)-(c-e)*(b-f) by unfold area; grind]
  exact (u.diff w).bound v w

theorem Region.ceiling (r : Region n x y) : mass (minor x y) ≤ n*n := by
  obtain ⟨h,b,a,z⟩ := r
  apply smallMass (relation x y).1
  · exact areaBound b a z
  · exact areaBound a h z
  · exact areaBound h b z
  · exact areaBound a b h
  · rw [sumHB]
    exact (b.diff h).bound a z
  · rw [sumHA]
    exact (h.diff a).bound b z
  rw [sumBA]
  exact (a.diff b).bound h z

theorem Region.bounds (r : Region n x y) : Box n x ∧ Box n y := by
  unfold Region Point at r
  unfold Box InBox
  omega

theorem unitCost (r : Box n x) : mass (minor x unit) ≤ n := by
  have width' := width r.2.1 r.2.2.2 r.2.2.1
  simp [mass,total,positive,minor,unit,area]
  omega

theorem unitCost' (r : Box n x) : mass (minor unit x) ≤ n := by
  have width' := width r.2.1 r.2.2.1 r.2.2.2
  simp [mass,total,positive,minor,unit,area]
  omega

theorem Region.nonzero (r : Region n x y) (pos : 0 < n) (room : n ≤ g)
    (ok : Unique x y g) : minor x y ≠ 0 := by
  intro bad
  have h0 := (zero.mp bad).1
  obtain ⟨a,b⟩ := r.bounds
  have l := relation x unit
  have t := relation unit y
  have x0 := ok.sharp (minor x unit) ⟨l.1,l.2.1,by rw [left,h0,Int.neg_zero]⟩
    (Int.le_trans (unitCost a) room)
  have y0 := ok.sharp (minor unit y) ⟨t.1,by rw [right,h0,Int.neg_zero],t.2.2⟩
    (Int.le_trans (unitCost' b) room)
  have sameX := (zero.mp x0).2.2.2
  have sameY := (zero.mp y0).2.2.2
  simp [minor,area,unit] at sameX sameY
  have pair : Kernel x y ⟨0,1,-1,0⟩ := by
    simp [Kernel,dot,total]
    omega
  have eq := ok.sharp _ pair (show 1 ≤ g by omega)
  contradiction

end Pinwheel.Collective.Tally
