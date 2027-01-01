import Pinwheel.Collective.SubscriptionDuets

/-! A disagreement at the head requires identical tails and vice versa.
This turns the independent row tests into an exact two-way choice of
whole names. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool}
  {rs : List (Row n)} {o : Row n} {v i j : Fin n}
  {mask : Option (List Bool)} {bs : List Bool} {home backup showAt : Fin n → Name} {onAir : Fin n → Bool}

theorem split_name (h : possible (grid u (r+1)) x) : x.headD 0 ≤ u ∧
    possible (grid u r) x.tail ∧ (x.headD 0)::x.tail = x := by
  rw [grid_succ] at h
  cases x <;> simp_all [possible]

theorem One.parts (h : One u (r+1) x y) :
    One u r x.tail y.tail ∧ (x.headD 0 = 0 ↔ y.headD 0 = 0) ∧
      (x.headD 0 = y.headD 0 ∨ x.tail = y.tail) := by
  have a := split_name h.1
  refine ⟨⟨a.2.1,?_⟩,?_⟩
  · rcases h.2 with rfl|m
    · exact .inl rfl
    cases x <;> cases y <;> simp_all [peers]
    grind
  rcases h.2 with rfl|m
  · exact ⟨Iff.rfl,.inl rfl⟩
  cases x <;> cases y <;> simp_all [adjacent,no_empty_peer,choice]
  grind

theorem One.select (h : One u (r+1) x y) (e : possible (grid u (r+1)) z) :
    (passes (duet u (x.headD 0) (y.headD 0)) (signal u (z.headD 0)) = true ∧
      (below x.tail z.tail ∨ below y.tail z.tail)) ↔ (below x z ∨ below y z) := by
  have s := split_name h.1
  have t := split_name h.valid.1
  have d := split_name e
  obtain ⟨_,p,q⟩ := h.parts
  rw [heard_duet s.1 t.1 p]
  conv => rhs; rw [←s.2.2,←t.2.2,←d.2.2,below,below]
  grind

theorem One.receive (h : One u r (home i) (backup i))
    (p : possible (grid u r) (showAt j)) :
    heard (dial u r home backup showAt) i j ↔
      below (home i) (showAt j) ∨ below (backup i) (showAt j) := by
  induction r generalizing home backup showAt
  · have x := h.1
    have y := h.valid.1
    have z (q : Name) (e : possible (grid u 0) q) : q = [] := by cases q <;> simp_all [grid,possible]
    simp [dial,heard,z _ x,z _ y,z _ p,below]
  rename_i r ih
  rw [dial,heard_cons,ih (home:=following home) (backup:=following backup) (showAt:=following showAt)
    h.parts.1 (split_name p).2.1]
  exact h.select p

theorem One.variable_test (h : One u r (home i) (backup i)) :
    Flexible (dial u r home backup showAt) i ↔ home i ≠ backup i := by
  induction r generalizing home backup showAt
  · have z (q : Name) (e : possible (grid u 0) q) : q = [] := by cases q <;> simp_all [grid,possible]
    simp [dial,Flexible,z _ h.1,z _ h.valid.1]
  rename_i r ih
  have w := ih (home:=following home) (backup:=following backup)
    (showAt:=following showAt) h.parts.1
  have z := (split_name h.1)
  have y := (split_name h.valid.1)
  rw [dial]
  simp only [Flexible,List.mem_cons,or_and_right,exists_or,exists_eq_left,duoRow,firstLetter]
  rw [both z.1 y.1]
  simp only [Flexible,following] at w
  rw [w]
  have q := h.parts.2.1
  grind

end Pinwheel.Collective.Subscription
