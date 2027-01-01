import Pinwheel.Collective.VolunteerEdges

/-! An unequal grid supports a lower tariff up to the layer preceding the
counted options. At the counted layer, switch to the outgoing tariff. -/
namespace Pinwheel.Collective.Volunteer

open Stars Subscription

variable {u r k d a b c n m s t : Nat} {w xs ys : List Nat} {x y z : Name}
  {l : Family} {f : Name → Bool} {alt : Name → Name} {j : Int}
  {rs ts : List (Row n)} {p q : Arc} {v : Int → Nat}

def trimmed (k : Nat) (v : Int → Nat) (j : Int) := if j < k then v j else 0

structure Rates (w : List Nat) (u k d t : Nat) (v : Int → Nat) : Prop where
  proper : Proper w
  larger : Larger w u
  pos : 0 < k
  high : k ≤ w.length
  enter : InBound w u k t
  leave : OutBound w u k d
  bottom : Bound w (trimmed k v) (t * number w (↑k-1))
  top : Bound w v (d * number w k)

theorem same_bill : due (trimmed k v) l (↑k-1) = due v l (↑k-1) := by
  unfold due total
  congr 1
  apply List.map_congr_left
  intro x m
  have y : rank x ≤ (k : Int) - 1 := of_decide_eq_true (List.mem_filter.mp m).2
  exact if_pos (by omega)

theorem Rates.floor (s : Rates w u k d t v) (h : Inside w l) (z : l.Nodup)
    (a : Antichain l) :
    due v l (↑k-1) ≤ t * mass w (↑k-1) (lit l) := by
  have y := s.pos
  have x := s.high
  have b := partial_charge s.proper h z a s.bottom (n:=k-1) (by omega)
  rw [show (↑(k-1) : Int) = ↑k-1 by omega,same_bill] at b
  rw [←Nat.mul_assoc,Nat.mul_comm _ t] at b
  apply Nat.le_of_mul_le_mul_right b
  exact positive s.proper (by omega) (by omega)

theorem Rates.step (s : Rates w u k d t v) (h : Inside w l) (z : l.Nodup)
    (a : Antichain l) (p : Valid w u l f alt) :
    due v l k + (signed l f k).length ≤ d * mass w k (reserve l f alt) := by
  have r := s.floor h z a
  have m := p.budget s.larger a h z s.leave s.enter
  have q := s.high
  have x := Nat.le_of_mul_le_mul_right (s.top k q) (positive s.proper (by omega) (by omega))
  rw [charges,Nat.add_right_comm,reserve_bill,Nat.mul_add]
  exact Nat.add_le_add (Nat.le_trans (Nat.add_le_add_right r _) m)
    (Nat.mul_le_mul x (h.count z))

theorem Rates.after (s : Rates w u k d t v) (h : Inside w l) (z : l.Nodup)
    (a : Antichain l) (p : Valid w u l f alt) (m : k ≤ n) (e : n ≤ w.length) :
    (due v l n + (signed l f k).length) * number w n ≤
    mass w n (reserve l f alt) * (d * number w k) := by
  induction m
  · have q := Nat.mul_le_mul_right (number w k) (s.step h z a p)
    rw [Nat.mul_comm d,Nat.mul_assoc] at q
    exact q
  rename_i i _ ih
  have g : 0 < number w i := positive s.proper (by omega) (by omega)
  have y := advance g (ih (by omega)) (fraction s.proper (p.safe.transfer a) i)
  rw [charges,Nat.add_right_comm,reserve_bill,Nat.add_mul,Nat.add_mul _ _ (d*number w k)]
  apply Nat.add_le_add _ (additional h z (s.top (i+1) e))
  simpa using y

theorem Rates.charge (s : Rates w u k d t v) (h : Inside w l) (z : l.Nodup)
    (a : Antichain l) (p : Valid w u l f alt) :
    total v l + (signed l f k).length ≤ d * number w k := by
  have q := s.after h z a p s.high (Nat.le_refl _)
  rw [h.end_at] at q
  have i : 0 < number w w.length := positive s.proper (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ i
  rw [Nat.mul_comm (d * _)]
  exact Nat.le_trans q (Nat.mul_le_mul_right _ mass_le)

end Pinwheel.Collective.Volunteer
