import Pinwheel.Collective.SubscriptionCharge

/-! Pay d for a primary and one for each volunteer. Any rank besides k
is charged the full d+1 whether or not it makes use of the extra bit. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool} {alt : Name → Name} {j : Int}

def tariff (u k : Nat) (j : Int) := if j = k then degree u k else degree u k + 1

def Peak (u r k : Nat) := Bound (grid u r) (tariff u k) (rate u r k)

theorem sum_tariff :
    degree u k * l.length + (l.filter f).length ≤
      total (tariff u k) l + (signed l f k).length := by
  induction l
  · simp [total,signed,enrolledAt]
  rename_i x l ih
  simp only [total,signed,enrolledAt] at ih ⊢
  simp only [List.length_cons,Nat.mul_succ,List.filter_cons,List.map_cons,List.sum_cons,tariff]
  by_cases e : rank x = k <;> cases p : f x <;> simp [tariff,e,p] at * <;> omega

theorem Safe.trade (s : Safe u l f alt) (h : Inside (grid u r) l)
    (d : l.Nodup) (a : Antichain l) (p : 0 < u) (lo : 0 < k) (hi : k ≤ r)
    (z : Plenty u r k) (b : Peak u r k) :
    degree u k * l.length + (l.filter f).length ≤ rate u r k := by
  exact Nat.le_trans sum_tariff (s.priced h d a p lo hi z b)

theorem peak_five : Peak 3 5 4 := by
  have h : ∀ i : Fin 6, tariff 3 4 i.val * number (grid 3 5) i.val ≤ rate 3 5 4 := by decide +kernel
  intro i e
  rw [width] at e
  exact h ⟨i,by omega⟩

theorem Safe.five (s : Safe 3 l f alt) (h : Inside (grid 3 5) l)
    (d : l.Nodup) (a : Antichain l) :
    8*l.length + (l.filter f).length ≤ 3240 := by
  exact s.trade h d a (by decide) (by decide) (by decide) (by unfold Plenty; decide +kernel) peak_five

end Pinwheel.Collective.Subscription
