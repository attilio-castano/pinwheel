import Pinwheel.Collective.VolunteerMasks
import Pinwheel.Collective.VolunteerShapes

/-! Row order can change failure dates. It cannot change final membership or
the existence of a spare letter. Charge all legal schedules. -/
namespace Pinwheel.Collective.Volunteer

open Stars Subscription

variable {u r k d a b c n m s t : Nat} {w xs ys : List Nat} {x y z : Name}
  {l : Family} {f : Name → Bool} {alt : Name → Name} {j : Int}
  {rs ts : List (Row n)} {p q : Arc}

theorem reordered (p : xs.Perm ys) (e : widths rs = xs) :
    ∃ ts, rs.Perm ts ∧ widths ts = ys := by
  induction p generalizing rs
  · exact ⟨rs,.refl _,e⟩
  · rename_i a x y _ ih
    cases rs
    · contradiction
    rename_i r rs
    obtain ⟨q,t⟩ := List.cons.inj e
    obtain ⟨ts,h,g⟩ := ih t
    exact ⟨r::ts,h.cons r,congr (congrArg List.cons q) g⟩
  · cases rs
    · contradiction
    rename_i a rs
    cases rs
    · simp [widths] at e
    rename_i b rs
    obtain ⟨q,t⟩ := List.cons.inj e
    obtain ⟨r,s⟩ := List.cons.inj t
    exact ⟨b::a::rs,.swap _ _ _,congr (congrArg List.cons r) (congr (congrArg List.cons q) s)⟩
  rename_i x y z _ _ h g
  obtain ⟨ts,q,t⟩ := h e
  obtain ⟨us,r,u⟩ := g t
  exact ⟨us,q.trans r,u⟩

theorem conserve (p : rs.Perm ts) (h : Isolates rs) :
    Isolates ts ∧ volunteers rs = volunteers ts := by
  constructor
  · simpa only [Isolates,heard,p.mem_iff] using h
  have t (us : List (Row n)) (i : Fin n) : flex us i = true ↔ Flexible us i := by
    simp [flex]
  have q : flex rs = flex ts := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [t,t]
    simp only [Flexible,p.mem_iff]
  rw [volunteers,volunteers,q]

theorem participants (rs : List (Row n)) : volunteers rs ≤ n := by
  simpa only [volunteers,List.length_finRange] using List.length_filter_le (flex rs) (List.finRange n)

theorem charge (h : Isolates rs) (e : cost (widths rs) ≤ 25) :
    8*n + volunteers rs ≤ 3240 := by
  by_cases q : 360 < n
  · rcases (competitive h e q).shape with g|m
    · obtain ⟨ts,p,y⟩ := reordered g (rs:=rs) rfl
      obtain ⟨a,b⟩ := conserve p h
      rw [b]
      exact five_rows a y
    obtain ⟨ts,p,y⟩ := reordered m (rs:=rs) rfl
    obtain ⟨a,b⟩ := conserve p h
    have := mixed_rows a y q
    omega
  have := participants rs
  omega

theorem necessary (h : Supports 25 n c) : c ≤ n ∧ 8*n + c ≤ 3240 := by
  obtain ⟨rs,a,e,b⟩ := h
  have q := participants rs
  have t := charge a e
  omega

end Pinwheel.Collective.Volunteer
