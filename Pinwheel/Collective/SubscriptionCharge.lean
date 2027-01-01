import Pinwheel.Collective.SubscriptionBudget

/-! Keep the extra cost of the marked edges exactly once. Later layers
must avoid both the ordinary upward shadow and the extra addresses. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool} {alt : Name → Name} {j : Int} {v : Int → Nat}

def rate (u r k : Nat) := degree u k * number (grid u r) k

def Plenty (u r k : Nat) :=
  rate u r k ≤ spread u r k.pred * number (grid u r) (↑k-1)

theorem width (u r : Nat) : (grid u r).length = r := by
  simp [grid]

theorem proper (h : 0 < u) : Proper (grid u r) := by
  intro b m
  simp [grid] at m
  omega

theorem first_charge (h : Inside (grid u r) l) (d : l.Nodup) (a : Antichain l)
    (p : 0 < u) (lo : 0 < k) (hi : k ≤ r)
    (z : Plenty u r k) (b : Bound (grid u r) v (rate u r k)) :
    due v l (↑k-1) ≤ spread u r k.pred * mass (grid u r) (↑k-1) (lit l) := by
  have w := width u r
  have e : (k.pred : Int) = (k : Int)-1 := by rw [Nat.pred_eq_sub_one]; omega
  have y := partial_charge (proper p) h d a b (n:=k.pred) (by rw [Nat.pred_eq_sub_one]; omega)
  rw [e] at y
  apply Nat.le_of_mul_le_mul_right _
    (positive (w:=grid u r) (k:=↑k-1) (proper p) (by omega) (by omega))
  apply Nat.le_trans y
  rw [Nat.mul_comm (spread _ _ _),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ z

theorem Safe.first (s : Safe u l f alt) (h : Inside (grid u r) l)
    (d : l.Nodup) (a : Antichain l) (p : 0 < u) (lo : 0 < k) (hi : k ≤ r)
    (z : Plenty u r k) (b : Bound (grid u r) v (rate u r k)) :
    due v l k + (signed l f k).length ≤ degree u k * mass (grid u r) k (reserve l f alt) := by
  have w := width u r
  have x := first_charge h d a p lo hi z b
  have y : v k ≤ degree u k := Nat.le_of_mul_le_mul_right (b k (by omega))
    (positive (w:=grid u r) (k:=k) (proper p) (by omega) (by omega))
  rw [charges,Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add x (Nat.add_le_add_right (Nat.mul_le_mul_right _ y) _))
    (s.budget h d a k)

theorem Safe.invoice (s : Safe u l f alt) (h : Inside (grid u r) l)
    (d : l.Nodup) (a : Antichain l) (p : 0 < u) (lo : 0 < k) (hi : k ≤ r)
    (z : Plenty u r k) (b : Bound (grid u r) v (rate u r k))
    (m : k ≤ n) (e : n ≤ r) :
    (due v l n + (signed l f k).length) * number (grid u r) n ≤
      mass (grid u r) n (reserve l f alt) * rate u r k := by
  have w := width u r
  induction m
  · have t := Nat.mul_le_mul_right (number (grid u r) k) (s.first h d a p lo hi z b)
    rw [Nat.mul_comm (degree u k),Nat.mul_assoc] at t
    exact t
  rename_i i _ ih
  have g : 0 < number (grid u r) i := positive (proper p) (by omega) (by omega)
  have y := advance g (ih (by omega)) (fraction (proper p) (s.transfer a) i)
  rw [charges,Nat.add_right_comm,reserve_bill,Nat.add_mul]
  rw [Nat.add_mul _ _ (rate u r k)]
  apply Nat.add_le_add _ (additional h d (b (i+1) (by omega)))
  simpa using y

theorem Safe.priced (s : Safe u l f alt) (h : Inside (grid u r) l)
    (d : l.Nodup) (a : Antichain l) (p : 0 < u) (lo : 0 < k) (hi : k ≤ r)
    (z : Plenty u r k) (b : Bound (grid u r) v (rate u r k)) :
    total v l + (signed l f k).length ≤ rate u r k := by
  have w := width u r
  have y := s.invoice h d a p lo hi z b (n:=(grid u r).length) (by omega) (by omega)
  rw [h.end_at,width] at y
  have q : 0 < number (grid u r) r := positive (proper p) (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ q
  rw [Nat.mul_comm (rate _ _ _)]
  exact Nat.le_trans y (Nat.mul_le_mul_right _ mass_le)

end Pinwheel.Collective.Subscription
