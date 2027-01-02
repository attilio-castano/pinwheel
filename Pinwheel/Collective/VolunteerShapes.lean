import Pinwheel.Collective.VolunteerExclude

/-! Only two grids survive above 360 seats, allowing arbitrary permutations
of every row, arbitrary masks, unused slots and any number of empty rows. -/
namespace Pinwheel.Collective.Volunteer

open Stars Subscription

variable {u r k d a b c n m s t : Nat} {w xs ys : List Nat} {x y z : Name}
  {l : Family} {f : Name → Bool} {alt : Name → Name} {j : Int}
  {rs ts : List (Row n)} {p q : Arc}

structure Competitive (w : List Nat) : Prop where
  proper : Proper w
  rows : w.length = 5
  letters : w.sum = 15
  many : 360 < capacity w

theorem competitive (h : Isolates rs) (e : cost (widths rs) ≤ 25) (q : 360 < n) :
    Competitive (widths rs) := by
  have d : cost (widths (strip rs)) = 25 := by
    have v := Nat.le_trans (strip_cost (rs:=rs)) e
    by_cases t : cost (widths (strip rs)) ≤ 24
    · have z := ceiling (s:=24) (opt:=true) ⟨t,h.stripped,by simp [Rule]⟩
      rw [small] at z
      omega
    omega
  have b := strip_rebate rs
  have t : strip rs = rs := List.Sublist.eq_of_length List.filter_sublist
    (Nat.le_antisymm (List.length_filter_le _ _) (by omega))
  have p : Proper (widths rs) := t ▸ (proper_strip (rs:=rs))
  have y := Nat.lt_of_lt_of_le q (h.limit p)
  have f : FitsBudget 25 (widths rs) := ⟨p,e⟩
  have a := f.count
  have r : (widths rs).length = 5 := by
    by_cases z : (widths rs).length = 5
    · exact z
    have m := row_test ⟨(widths rs).length,by omega⟩ z
    exact (Nat.not_lt_of_ge (Nat.le_trans (choose_widths e).compare m) y).elim
  rw [t,cost_formula,r] at d
  exact ⟨p,r,by omega,y⟩

theorem Competitive.one (h : Competitive w) (e : a ∈ w) : a = 2 ∨ a = 3 ∨ a = 4 := by
  by_cases f : a = 2 ∨ a = 3 ∨ a = 4
  · exact f
  have p := List.perm_cons_erase e
  have l := p.length_eq
  have b := income p
  rw [List.length_cons,h.rows] at l
  rw [List.sum_cons,h.letters] at b
  have q : (w.erase a).length * 1 ≤ (w.erase a).sum :=
    sum_low (fun _ m => h.proper _ (List.mem_of_mem_erase m))
  have m := add_letters (w:=w.erase a) (s:=15-a) (by omega) (by omega)
  rw [show (w.erase a).length = 4 by omega] at m
  have t := Nat.le_trans (better_perm p).2.2.compare (m.front (u:=a)).compare
  have g := one_test ⟨a,by omega⟩ (by simp; omega) (by simp; omega) (by simp; omega)
  exact (Nat.not_lt_of_ge (Nat.le_trans t g) h.many).elim

theorem Competitive.second (h : Competitive w) (e : 2 ∈ w) (v : b ∈ w.erase 2) :
    b = 3 ∨ b = 4 := by
  by_cases f : b = 3 ∨ b = 4
  · exact f
  have p := (List.perm_cons_erase e).trans ((List.perm_cons_erase v).cons 2)
  have l := p.length_eq
  have z := income p
  rw [List.length_cons,List.length_cons,h.rows] at l
  rw [List.sum_cons,List.sum_cons,h.letters] at z
  have g := h.one (List.mem_of_mem_erase v)
  have m := add_letters (w:=(w.erase 2).erase b) (s:=13-b) (by omega) (by omega)
  rw [show ((w.erase 2).erase b).length = 3 by omega] at m
  have t := Nat.le_trans (better_perm p).2.2.compare ((m.front (u:=b)).front (u:=2)).compare
  have a := two_tests ⟨b,by omega⟩ (by simp; omega) (by simp; omega)
  exact (Nat.not_lt_of_ge (Nat.le_trans t a) h.many).elim

theorem Competitive.shape (h : Competitive w) :
    w.Perm (grid 3 5) ∨ w.Perm target := by
  by_cases e : 2 ∈ w
  · have m : Even (w.erase 2) := by
      intro i a j b
      have s := h.second e a
      have t := h.second e b
      omega
    have p := List.perm_cons_erase e
    have l := p.length_eq
    have z := income p
    rw [List.length_cons,h.rows] at l
    rw [List.sum_cons,h.letters] at z
    have a := m.arrange
    rw [show (w.erase 2).length = 4 by omega,show (w.erase 2).sum = 13 by omega] at a
    exact .inr (p.trans (a.cons 2))
  have m : Even w := by
    intro i a j b
    have s := h.one a
    have t := h.one b
    have q : j ≠ 2 := by rintro rfl; contradiction
    omega
  have z := m.arrange
  rw [h.rows,h.letters] at z
  exact .inl z

end Pinwheel.Collective.Volunteer
