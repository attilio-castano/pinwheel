import Pinwheel.Collective.RoundsChain

/-! The price lost by forgetting the order of the senders within a column. -/
namespace Pinwheel.Collective.Rounds

variable {m q n r t i j k v b : Nat}

def fact : Nat → Nat
  | 0 => 1
  | p+1 => (p+1)*fact p

theorem increase (t p : Nat) : (t+1)^(p+1) ≤ t^(p+1) + (p+1)*(t+1)^p := by
  induction p
  · simp
  · rename_i p ih
    rw [Nat.pow_succ _ (p+1),Nat.pow_succ t (p+1),Nat.succ_mul (p+1)]
    rw [Nat.mul_succ,← Nat.add_assoc]
    apply Nat.add_le_add_right
    apply Nat.le_trans (Nat.mul_le_mul_right t ih)
    rw [Nat.add_mul]
    apply Nat.add_le_add_left
    rw [Nat.mul_assoc,Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem sortCost (r : Nat) (n : Nat) (pos : 0 < n) :
    n^r ≤ fact r * span r n := by
  induction r generalizing n
  · simp [fact,span]
    omega
  · rename_i r ih
    clear pos
    induction n
    · simp
    · rename_i n prev
      rw [span_succ,Nat.mul_add]
      apply Nat.le_trans (increase n r)
      apply Nat.add_le_add prev
      rw [fact,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (ih _ (Nat.succ_pos n))

theorem priced {p : Nat} (tree : Solves q (Parity m q) 1 k (Domain m q n))
    (extra : p < q) (size : 0 < n) : (n^p)^m ≤ (fact p)^m*(p+1)^k := by
  have c := staircase tree extra size
  have b := Nat.pow_le_pow_left (sortCost p n size) m
  rw [Nat.mul_pow] at b
  exact Nat.le_trans b (Nat.mul_le_mul_left _ c)

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 8192 in
theorem columns : (fact 511)^2 < 2^7737 := by
  decide +kernel

set_option exponentiation.threshold 8192 in
theorem panel (tree : Solves 512 (Parity 2 512) 1 k (Domain 2 512 (2^48))) :
    4592 ≤ k := by
  have q := priced (p:=511) tree (by decide) (by decide)
  change ((2^48)^511)^2 ≤ (fact 511)^2 * (2^9)^k at q
  have r := Nat.lt_of_le_of_lt q (Nat.mul_lt_mul_of_pos_right columns
    (by exact Nat.pow_pos (by decide)))
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add] at r
  have a := (Nat.pow_lt_pow_iff_right (a:=2) (by decide)).mp r
  omega

end Pinwheel.Collective.Rounds
