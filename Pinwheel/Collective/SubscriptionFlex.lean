import Pinwheel.Collective.SubscriptionVacant

/-! A participant consumes one flexibility credit if it can accept more
than one letter in any one test. Count even unused permissions. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool}
  {rs : List (Row n)} {o : Row n} {v i j : Fin n}
  {mask : Option (List Bool)} {bs : List Bool} {code : Fin n → Name}

theorem records (h : Isolates rs) :
    ∃ c : Fin n → Name, (∀ i, Cert rs i (c i)) ∧ Separated c ∧ Inside (widths rs) (names c) := by
  have y (i : Fin n) := ((h i i).mpr rfl).record
  let c (i : Fin n) := (y i).choose
  have m (i : Fin n) : Cert rs i (c i) := (y i).choose_spec
  refine ⟨c,m,?_,?_⟩
  · exact fun i j e => (h i j).mp ((m i).deliver (m j) e)
  intro x e
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
  exact (m i).ok

theorem flex_price (h : Isolates rs) (w : widths rs = grid u r) (p : 0 < u)
    (lo : 0 < k) (hi : k ≤ r) (z : Plenty u r k) (b : Peak u r k) :
    degree u k * n + volunteers rs ≤ rate u r k := by
  obtain ⟨c,g,a,x⟩ := records h
  rw [w] at x
  have e := eligibility.trade x a.distinct a.proper p lo hi z b
  have y := can_count h w g
  rw [show (names c).length = n by simp [names]] at e
  omega

theorem five_rows (h : Isolates rs) (w : widths rs = grid 3 5) :
    8*n + volunteers rs ≤ 3240 := by
  exact flex_price h w (by decide) (by decide) (by decide) (by unfold Plenty; decide +kernel) peak_five

theorem forty (h : Isolates rs) (w : widths rs = grid 3 5) (p : 400 ≤ n) :
    volunteers rs ≤ 40 := by
  have := five_rows h w
  omega

end Pinwheel.Collective.Subscription
