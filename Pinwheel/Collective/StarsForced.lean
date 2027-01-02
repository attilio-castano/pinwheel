import Pinwheel.Collective.StarsFleet

/-! An attempted cheaper invitation with 379 or more participants can
have neither surplus rows nor unused slots, even at zero width. -/
namespace Pinwheel.Collective.Stars

variable {u v m n a b d : Nat} {i j k : Int} {w xs ys : List Nat} {s t : Nat} {opt : Bool} {rs : List (Row n)} {x : Name}

theorem forced_count (p : FitsBudget 25 w) (h : 378 < capacity w) : w.length = 5 := by
  by_cases e : w.length = 5
  · exact e
  have b := p.count
  have t := rows ⟨w.length,by omega⟩ e
  exact (Nat.not_lt_of_ge (Nat.le_trans (choose_widths p.2).compare t) h).elim

theorem forced_letter (p : FitsBudget 25 w) (h : 378 < capacity w) (e : a ∈ w) : a = 3 := by
  by_cases v : a = 3
  · exact v
  have q := List.perm_cons_erase e
  have y := forced_count p h
  have b := q.length_eq
  rw [List.length_cons] at b
  have r : (w.erase a).length = 4 := by omega
  have c := p.2
  rw [cost_formula,income q,List.sum_cons] at c
  have u : (w.erase a).length * 1 ≤ (w.erase a).sum :=
    sum_low (fun i m => p.1 _ (List.mem_of_mem_erase m))
  have t := edge_width ⟨a,by omega⟩ v
  have m := add_letters (w:=w.erase a) (s:=15-a) (by omega) (by omega)
  rw [r] at m
  have g := Nat.le_trans (better_perm q).2.2.compare (m.front (u:=a)).compare
  exact (Nat.not_lt_of_ge (Nat.le_trans g t) h).elim

theorem forced (p : FitsBudget 25 w) (h : 378 < capacity w) :
    w = List.replicate 5 3 := by
  have a := List.eq_replicate_of_mem (fun u => forced_letter (a:=u) p h)
  rw [forced_count p h] at a
  exact a

theorem strip_rebate (rs : List (Row n)) :
    cost (widths (strip rs)) + rs.length ≤ cost (widths rs) + (strip rs).length := by
  induction rs
  · exact Nat.le_refl _
  rename_i r rs ih
  simp [cost,widths,strip,List.filter_cons] at ih ⊢
  split <;> simp_all <;> omega

theorem force_schedule (h : Isolates rs) (e : cost (widths rs) ≤ 25) (q : 378 < n) :
    widths rs = List.replicate 5 3 := by
  have d := forced (w:=widths (strip rs)) ⟨proper_strip,Nat.le_trans strip_cost e⟩
    (Nat.lt_of_lt_of_le q (h.stripped.limit proper_strip))
  have b := strip_rebate rs
  rw [d, show cost (List.replicate 5 3) = 25 by decide] at b
  have t : strip rs = rs := List.Sublist.eq_of_length List.filter_sublist
    (Nat.le_antisymm (List.length_filter_le _ _) (by omega))
  rw [t] at d
  exact d

theorem optional_min (q : 297 < n) (m : n ≤ 405) :
    (∃ rs : List (Row n), Realizes true s rs) ↔ 25 ≤ s := by
  constructor
  · rintro ⟨rs,h⟩
    by_cases b : 25 ≤ s
    · exact b
    have e := ceiling (opt:=true) (s:=24) (rs:=rs) ⟨Nat.le_trans h.1 (by omega),h.2⟩
    rw [small] at e
    omega
  intro b
  obtain ⟨rs,t,p⟩ := (invitation (s:=25) (opt:=true) (n:=n)).mpr (by rw [twenty_five.1]; exact m)
  exact ⟨rs,Nat.le_trans t b,p⟩

theorem mandatory_min (q : 320 < n) (m : n ≤ 400) :
    (∃ rs : List (Row n), Realizes false s rs) ↔ 26 ≤ s := by
  constructor
  · rintro ⟨rs,h⟩
    by_cases b : 26 ≤ s
    · exact b
    have e := ceiling (opt:=false) (s:=25) (rs:=rs) ⟨Nat.le_trans h.1 (by omega),h.2⟩
    rw [twenty_five.2.1] at e
    omega
  intro b
  obtain ⟨rs,t,p⟩ := (invitation (s:=26) (opt:=false) (n:=n)).mpr (by rw [twenty_five.2.2]; exact m)
  exact ⟨rs,Nat.le_trans t b,p⟩

end Pinwheel.Collective.Stars
