import Pinwheel.Collective.DispatchGroups

/-! Round the invitation and price volume to an integral depth. The same inequality
also prices an extra reserve endpoint in each column. -/
namespace Pinwheel.Collective.Dispatch

variable {n b k s m q u v : Nat}

theorem deleted (m q : Nat) : (q+1)*(q+1)^m ≤ (q+1)*q^m + m*(q+1)^m := by
  induction m
  · simp
  rename_i m ih
  have e := Nat.mul_le_mul_right (q+1) ih
  rw [Nat.add_mul _ (m*_) _,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at e
  rw [←Nat.pow_succ, Nat.mul_succ (q^m), Nat.mul_add, ← Nat.pow_succ] at e
  have l := Nat.mul_le_mul_left (q+1) (Nat.pow_le_pow_left (Nat.le_succ q) m)
  rw [Nat.mul_comm _ ((q+1)^m),←Nat.pow_succ] at l
  rw [Nat.succ_mul m]
  simp only [Nat.succ_eq_add_one] at l e
  omega

theorem retain (m q : Nat) (a : 4*m ≤ q) : 3*q^m ≤ 4*(q-1)^m := by
  cases q
  · have : m = 0 := by omega
    simp [this]
  rename_i q
  have u := Nat.mul_le_mul_left 4 (deleted m q)
  have v := Nat.mul_le_mul_right ((q+1)^m) a
  rw [Nat.mul_assoc 4] at v
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
  simp only [Nat.add_sub_cancel,Nat.succ_eq_add_one]
  rw [Nat.mul_left_comm _ 3, Nat.mul_left_comm _ 4]
  omega

theorem extra_price (m q : Nat) (a : 2*m ≤ q+1) : (q+1)^m ≤ 2*q^m := by
  have p := deleted m q
  have v := Nat.mul_le_mul_right ((q+1)^m) a
  rw [Nat.mul_assoc 2] at v
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
  rw [Nat.mul_left_comm _ 2]
  simp only [Nat.succ_eq_add_one]
  omega

theorem enough_width (h : 4*(k+1) ≤ 2^b) : 0 < b := by
  cases b
  · simp at h
    omega
  omega

theorem ratio (hb : 4*m ≤ 2^b) (hs : 4*m ≤ 2^s) :
    2^(m*b+s*m) < 2*((2^b-1)^m*(2^s-1)^m) := by
  have u := Nat.mul_le_mul (retain m _ hb) (retain m _ hs)
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 4 _ 4] at u
  rw [Nat.pow_add,Nat.mul_comm m b,Nat.pow_mul,Nat.pow_mul]
  have z := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos b) (n:=m)) (Nat.pow_pos (Nat.two_pow_pos s) (n:=m))
  omega

theorem interactive {T : Forum ((k+1)*b) s}
    (hb : 4*(k+1) ≤ 2^b) (hs : 4*(k+1) ≤ 2^s) (e : Answers T k) :
    (k+1)*b+s*(k+1) ≤ T.depth := by
  have q := Nat.mul_le_mul_left 2 (attainable (enough_width hb) (enough_width hs) e)
  have p := Nat.lt_of_lt_of_le (ratio hb hs) q
  rw [Nat.mul_comm 2 (2^_),←Nat.pow_succ] at p
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp p)

end Pinwheel.Collective.Dispatch
