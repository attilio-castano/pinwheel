import Pinwheel.Collective.DispatchMaximum

/-! Spend one comparison on a public staffing bit only when requested.
The remaining positions implement a single ordered contest, with no runtime arithmetic. -/
namespace Pinwheel.Collective.Dispatch

variable {n s a j : Nat} {i v : Fin n} {x y : Fin (2^s)} {r : Price s} {p : Offer s}

structure Format (n s : Nat) where
  width : Nat
  bid : Fin n → Fin (2^s) → Nat
  fallback : Offer s → Nat

structure Good (F : Format n s) : Prop where
  bid_fit : ∀ i u, F.bid i u + 1 < 2^F.width
  fallback_fit : ∀ p, F.fallback p + 1 < 2^F.width
  priority : ∀ i j u w, F.bid i u < F.bid j w ↔ u.val*n+i.val < w.val*n+j.val
  above : ∀ i u r, F.fallback (some r) < F.bid i u ↔ r.val ≤ u.val
  below : ∀ i u r, F.bid i u < F.fallback (some r) ↔ u.val < r.val
  prebook : ∀ i u, F.bid i u < F.fallback none

def marked (n s a : Nat) : Format n s where
  width := s+a+1
  bid i u := 2*(u.val*n+i.val)+1
  fallback p := match p with
    | none => 2*(2^s*n)+1
    | some r => 2*(r.val*n)

def dense (n s a : Nat) : Format n s where
  width := s+a
  bid i u := u.val*(n+1)+i.val+1
  fallback p := (p.getD (Fin.last _)).val*(n+1)

theorem headroom {b : Nat} (m : 0 < s) (e : b < 2^a) : 2^s*b+1 < 2^(s+a) := by
  have h := Nat.mul_le_mul_left (2^s) e
  rw [Nat.mul_succ] at h
  have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ s from m)
  rw [Nat.pow_add]
  omega

theorem ahead : r.val ≤ x.val → r.val*n ≤ x.val*n+i.val := by
  intro h
  exact Nat.le_trans (Nat.mul_le_mul_right n h) (Nat.le_add_right _ _)

theorem high (x : Fin (2^s)) (i : Fin n) :
    x.val*n+i.val < 2^s*n := by
  simpa using blocks (k:=0) x.isLt i.isLt

theorem packed (m : 0 < s) (h : n < 2^a) : Good (marked n s a) := by
  constructor
  · intro i x
    have b := high x i
    have p := headroom m h
    simp only [marked,Nat.pow_succ]
    omega
  · intro p
    have e := headroom m h
    cases p <;> simp only [marked,Nat.pow_succ]
    · omega
    rename_i r
    have y := Nat.mul_le_mul_right n (Nat.le_of_lt_succ r.isLt)
    omega
  · intro i j u w
    simp [marked]
  · intro i u r
    simp only [marked]
    rcases Nat.lt_or_ge u.val r.val with b|b
    · have l := blocks (k:=0) b i.isLt
      omega
    · have l := ahead (i:=i) b
      omega
  · intro i u r
    simp only [marked]
    rcases Nat.lt_or_ge u.val r.val with b|b
    · have l := blocks (k:=0) b i.isLt
      omega
    · have l := ahead (i:=i) b
      omega
  · intro i u
    simpa [marked] using high u i

theorem dense_high (i : Fin n) (b : x.val < j) :
    x.val*(n+1)+i.val+1 < j*(n+1) := by
  have q := Nat.mul_le_mul_right (n+1) b
  rw [Nat.succ_mul] at q
  omega

theorem dense_price (i : Fin n) (u : Fin (2^s)) (r : Price s) :
    (r.val*(n+1) < u.val*(n+1)+i.val+1 ↔ r.val ≤ u.val) ∧
    (u.val*(n+1)+i.val+1 < r.val*(n+1) ↔ u.val < r.val) := by
  rcases Nat.lt_or_ge u.val r.val with b|b
  · have l := dense_high i b
    omega
  have l := Nat.mul_le_mul_right (n+1) b
  omega

theorem compact (m : 0 < s) (h : n+1 < 2^a) : Good (dense n s a) := by
  have e := headroom m h
  constructor
  · intro i x
    have b := dense_high i x.isLt
    simp only [dense]
    omega
  · intro p
    have b := Nat.mul_le_mul_right (n+1) (Nat.le_of_lt_succ (p.getD (Fin.last _)).isLt)
    simp only [dense]
    omega
  · intro i j u w
    simp only [dense,Nat.add_lt_add_iff_right,earlier (Nat.lt_succ_of_lt i.isLt)
    (Nat.lt_succ_of_lt j.isLt),earlier i.isLt j.isLt]
  · exact fun i u r => (dense_price i u r).1
  · exact fun i u r => (dense_price i u r).2
  · exact fun i u => dense_high i u.isLt

end Pinwheel.Collective.Dispatch
