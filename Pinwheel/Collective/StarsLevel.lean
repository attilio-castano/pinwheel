import Std

/-! A zero at one position means no requirement. All positive letters there are
mutually incomparable. The widths need not agree. -/
namespace Pinwheel.Collective.Stars

variable {u v m n a b d : Nat} {i j k : Int} {w xs ys : List Nat}

abbrev Name := List Nat
abbrev Family := List Name

def below : Name → Name → Prop
  | [],[] => True
  | a::x,b::y => (a = 0 ∨ a = b) ∧ below x y
  | _,_ => False

def possible : List Nat → Name → Prop
  | [],[] => True
  | u::w,a::x => a ≤ u ∧ possible w x
  | _,_ => False

def rank : Name → Int
  | [] => 0
  | a::x => if a = 0 then rank x else rank x + 1

def colors (l : Family) : Nat → Family
  | 0 => []
  | u+1 => l.map (List.cons (u+1)) ++ colors l u

def layer : List Nat → Int → Family
  | [],k => if k = 0 then [[]] else []
  | u::w,k => (layer w k).map (List.cons 0) ++ colors (layer w (k-1)) u

def number : List Nat → Int → Nat
  | [],k => if k = 0 then 1 else 0
  | u::w,k => number w k + u*number w (k-1)

variable {x y z : Name} {l : Family}

theorem length_colors : (colors l u).length = u*l.length := by
  induction u
  · simp [colors]
  rename_i u ih
  simp [colors,ih,Nat.succ_mul,Nat.add_comm]

theorem size : (layer w k).length = number w k := by
  induction w generalizing k
  · simp [layer,number]; split <;> rfl
  rename_i u w ih
  simp only [layer,List.length_append,List.length_map,length_colors,number,ih]

theorem mem_colors : a::x ∈ colors l u ↔ 0 < a ∧ a ≤ u ∧ x ∈ l := by
  induction u
  · simp [colors]; omega
  rename_i u ih
  simp [colors,ih]
  grind

theorem no_empty : [] ∉ colors l u := by
  induction u <;> simp [colors, *]

theorem mem_layer : x ∈ layer w k ↔ possible w x ∧ rank x = k := by
  induction w generalizing x k
  · cases x <;> simp [layer,possible,rank] <;> grind
  rename_i u w ih
  cases x
  · simp [layer,no_empty,possible]
  rename_i a x
  simp [layer,mem_colors,possible,ih,rank]
  grind

theorem unique_cons {a : Nat} (h : l.Nodup) : (l.map (List.cons a)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact List.Pairwise.imp (fun {_ _} ne eq => ne (List.cons.inj eq).2) h

theorem unique_colors (h : l.Nodup) : (colors l u).Nodup := by
  induction u
  · exact List.nodup_nil
  rename_i u ih
  rw [colors,List.nodup_append]
  refine ⟨unique_cons h,ih,?_⟩
  intro y e _ m eq
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp e
  rw [←eq,mem_colors] at m
  omega

theorem distinct : (layer w k).Nodup := by
  induction w generalizing k
  · simp [layer]; split <;> simp
  rename_i u w ih
  rw [layer,List.nodup_append]
  refine ⟨unique_cons ih,unique_colors ih,?_⟩
  intro y e _ m eq
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp e
  rw [←eq,mem_colors] at m
  omega

theorem possible.rank_bounds (h : possible w x) : 0 ≤ rank x ∧ rank x ≤ (w.length : Int) := by
  induction w generalizing x
  · cases x <;> simp_all [possible,rank]
  rename_i u w ih
  cases x
  · contradiction
  rename_i a x
  have z := ih (show possible w x from h.2)
  simp only [rank,List.length_cons,Int.natCast_add,Int.natCast_one]
  split <;> omega

theorem outside (e : k < 0 ∨ (w.length : Int) < k) : number w k = 0 := by
  rw [←size]
  suffices layer w k = [] from by rw [this]; rfl
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x h
  obtain ⟨m,z⟩ := mem_layer.mp h
  have := m.rank_bounds
  omega

end Pinwheel.Collective.Stars
