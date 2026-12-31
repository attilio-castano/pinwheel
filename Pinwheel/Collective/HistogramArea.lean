import Pinwheel.Collective.HistogramSquare

/-! Bound the four triangle determinants and their pair sums.
Each pair sum is the determinant of two disjoint differences. -/
namespace Pinwheel.Collective.Histogram

variable {u v w x y : Four} {g i j k n m : Int}
variable {a b c d e f l r : Int}

def area (a b c d e f : Int) := a*(e-f) + b*(f-d) + c*(d-e)

def mag (a : Int) : Int := a.natAbs

theorem width (ha : InBox k a) (hb : InBox k b) (hc : InBox k c) :
    max (b-c) 0 + max (c-a) 0 + max (a-b) 0 ≤ k := by
  unfold InBox at *
  omega

theorem product (b : Int) (ok : InBox k a) : a*b ≤ k * max b 0 := by
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.le_max_left _ _) ok.1)
    (Int.mul_le_mul_of_nonneg_right ok.2 (Int.le_max_right _ _))

theorem maximum (ha : InBox k a) (hb : InBox k b) (hc : InBox k c)
    (hd : InBox k d) (he : InBox k e) (hf : InBox k f) : area a b c d e f ≤ k*k := by
  have big := Int.mul_le_mul_of_nonneg_left (width hd he hf) (Int.le_trans ha.1 ha.2)
  simp only [Int.mul_add] at big
  have p := product (e-f) ha
  have q := product (f-d) hb
  have r := product (d-e) hc
  unfold area
  omega

theorem triangle (ha : InBox k a) (hb : InBox k b) (hc : InBox k c)
    (hd : InBox k d) (he : InBox k e) (hf : InBox k f) :
    small (limit k) (area a b c d e f) := by
  have p := maximum ha hb hc hd he hf
  have q := maximum ha hc hb hd hf he
  have flip : area a c b d f e = -area a b c d e f := by unfold area; grind
  have nonnegative : 0 ≤ (k-1)*(k-1) := by
    by_cases h : 0 ≤ k-1
    · exact Int.mul_nonneg h h
    exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  unfold small limit
  omega

theorem mag_mul (a b : Int) : mag (a*b) = mag a * mag b := by
  simp [mag,Int.natAbs_mul]

def Widths (k a b : Int) := mag a ≤ k ∧ mag b ≤ k ∧ (mag a < k ∨ mag b < k)

theorem straight (p : Fine k x) : Widths k (x.b-x.h) (x.a-x.z) := by
  unfold Fine Inner Box Inside InBox at p
  unfold Widths mag
  omega

theorem crossed (p : Fine k x) : Widths k (x.h-x.a) (x.b-x.z) := by
  unfold Fine Inner Box Inside InBox at p
  unfold Widths mag
  omega

theorem last (p : Fine k x) : Widths k (x.a-x.b) (x.h-x.z) := by
  unfold Fine Inner Box Inside InBox at p
  unfold Widths mag
  omega

theorem prodBound (u : mag a ≤ i) (v : mag b ≤ j) : mag (a*b) ≤ i*j := by
  rw [mag_mul]
  apply Int.mul_le_mul u v
  · unfold mag
    omega
  unfold mag at u
  omega

theorem diagonal (p : Widths k a b) (q : Widths k c d) :
    small (limit k) (a*d - b*c) := by
  suffices mag (a*d) + mag (b*c) ≤ limit k by
    unfold mag at this
    unfold small
    omega
  have eq : (k-1)*k + k*(k-1) + 1 = limit k := by unfold limit; grind
  obtain ⟨ak,bk,p⟩ := p
  obtain ⟨ck,dk,q⟩ := q
  rcases p with u|u <;> rcases q with v|v
  · have l := prodBound (Int.le_sub_one_of_lt u) dk
    have r := prodBound bk (Int.le_sub_one_of_lt v)
    omega
  · have l := prodBound (Int.le_sub_one_of_lt u) (Int.le_sub_one_of_lt v)
    have r := prodBound bk ck
    unfold limit
    omega
  · have l := prodBound ak dk
    have r := prodBound (Int.le_sub_one_of_lt u) (Int.le_sub_one_of_lt v)
    unfold limit
    omega
  have l := prodBound ak (Int.le_sub_one_of_lt v)
  have r := prodBound (Int.le_sub_one_of_lt u) ck
  omega

end Pinwheel.Collective.Histogram
