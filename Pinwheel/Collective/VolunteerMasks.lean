import Pinwheel.Collective.VolunteerLayer
import Pinwheel.Collective.SubscriptionFlex

/-! Use only replacements present in the original row. An embedding in the
common alphabet can otherwise introduce options which no mask implements. -/
namespace Pinwheel.Collective.Volunteer

open Stars Subscription

variable {u r k d a b c n m s t : Nat} {w xs ys : List Nat} {x y z : Name}
  {l : Family} {f : Name → Bool} {alt : Name → Name} {j : Int}
  {rs ts : List (Row n)} {p q : Arc}
  {i : Fin n} {code : Fin n → Name}

def Free (w : List Nat) (u : Nat) (l : Family) (x : Name) :=
  ∃ y ∈ peers u x, possible w y ∧ ∀ z ∈ l, ¬below y z

noncomputable def licensed (w : List Nat) (u : Nat) (l : Family) (x : Name) : Bool := by
  classical
  exact decide (Free w u l x)

noncomputable def alternate (w : List Nat) (u : Nat) (l : Family) (x : Name) : Name := by
  classical
  exact if h : Free w u l x then h.choose else []

theorem permitted : licensed w u l x = true ↔ Free w u l x := by
  simp [licensed]

theorem valid : Valid w u l (licensed w u l) (alternate w u l) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  all_goals intro x _ e
  all_goals have y := permitted.mp e
  all_goals rw [alternate,dif_pos y]
  · exact y.choose_spec.1
  · exact y.choose_spec.2.2
  exact y.choose_spec.2.1

theorem vary (p : palette rs i x) (a : possible (widths rs) x) (w : Larger (widths rs) u)
    (e : Flexible rs i) : ∃ y ∈ peers u x, palette rs i y ∧ possible (widths rs) y := by
  induction rs generalizing x
  · simp [Flexible] at e
  rename_i o rs ih
  cases x
  · contradiction
  rename_i b x
  rw [palette] at p
  change b ≤ o.width ∧ possible (widths rs) x at a
  obtain ⟨q,m,f⟩ := e
  rcases List.mem_cons.mp m with rfl|g
  · obtain ⟨t,v,h⟩ := other rfl p.1 f
    obtain ⟨s,k,d,y⟩ := choice.mp v
    have b' := Nat.le_trans d (w _ List.mem_cons_self)
    exact ⟨t::x,adjacent.mpr (.inl ⟨choice.mpr ⟨s,k,b',y⟩,rfl⟩),⟨h,p.2⟩,d,a.2⟩
  obtain ⟨y,v,h,m⟩ := ih p.2 a.2 (fun _ z => w _ (List.mem_cons_of_mem _ z)) ⟨_,g,f⟩
  exact ⟨b::y,adjacent.mpr (.inr ⟨rfl,v⟩),⟨p.1,h⟩,a.1,m⟩

theorem free (h : Isolates rs) (w : Larger (widths rs) u)
    (c : ∀ i, Cert rs i (code i)) (e : Flexible rs i) :
    Free (widths rs) u (names code) (code i) := by
  obtain ⟨y,q,m,b⟩ := vary (recorded (c i)) (c i).ok w e
  refine ⟨y,q,b,?_⟩
  intro z p a
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp p
  have t := (h i j).mp (m.heard (c j) a)
  rw [←t] at a
  exact different q a

theorem paid (h : Isolates rs) (w : Larger (widths rs) u) (c : ∀ i, Cert rs i (code i)) :
    volunteers rs ≤ ((names code).filter (licensed (widths rs) u (names code))).length := by
  rw [volunteers,names,List.filter_map,List.length_map]
  apply List.Nodup.length_le_of_subset (List.Nodup.sublist List.filter_sublist (List.nodup_finRange _))
  intro i e
  obtain ⟨p,q⟩ := List.mem_filter.mp e
  exact List.mem_filter.mpr ⟨p,permitted.mpr (free h w c (i:=i) (by simpa [flex] using q))⟩

theorem mixed_rows (h : Isolates rs) (w : widths rs = target) (p : 360 < n) :
    8*n + volunteers rs ≤ 3115 := by
  obtain ⟨c,g,a,x⟩ := records h
  have t := paid h (u:=4) (by rw [w]; exact costs.larger) g
  rw [w] at x t
  have y : (names c).length = n := by simp [names]
  have b := smaller x a.distinct a.proper valid (by omega)
  omega

end Pinwheel.Collective.Volunteer
