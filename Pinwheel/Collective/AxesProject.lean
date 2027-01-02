import Pinwheel.Collective.AxesSplit

/-! The two disjoint restrictions solve two independent copies of inner product. -/
namespace Pinwheel.Collective.Axes

open Rectangle (Label Box Board dot sum size mass whole matrix votes hits active Correct)
variable {n d e : Nat} {x z y u v : Label} {l : List Box} {r q : Box}

theorem firstAxis (h : Split d e l) (p : z.length = e) :
    Correct d [(left d e l).map (lift e z)] := by
  intro x y a b
  simp only [Rectangle.read,Bool.xor_false]
  apply Bool.eq_iff_iff.mpr
  simp only [active,List.any_map,List.any_eq_true,Function.comp_apply,lift,Box.holds,
    Bool.and_eq_true,Bool.or_eq_true]
  constructor
  · rintro ⟨r,m,t|t,u⟩
    · rw [←h.first x (zero e) y a zeros b]
      exact List.any_eq_true.mpr ⟨r,(List.mem_filter.mp m).1,by simp [Box.holds,t,u]⟩
    rw [←h.first x z y a p b]
    exact List.any_eq_true.mpr ⟨r,(List.mem_filter.mp m).1,by simp [Box.holds,t,u]⟩
  rw [←h.first x z y a p b]
  intro g
  obtain ⟨r,m,t⟩ := List.any_eq_true.mp g
  simp only [Box.holds,Bool.and_eq_true] at t
  exact ⟨r,List.mem_filter.mpr ⟨m,forward.mpr ⟨_,b,t.2⟩⟩,.inr t.1,t.2⟩

theorem secondAxis (h : Split d e l) :
    Correct e [(right d e l).map (low d)] := by
  intro z v p t
  simp only [Rectangle.read,Bool.xor_false]
  apply Bool.eq_iff_iff.mpr
  rw [←h.last (zero d) z v zeros p t]
  simp only [active,List.any_map,List.any_eq_true,Function.comp_apply,low,Box.holds,
    Bool.and_eq_true,right,List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨r,⟨m,_⟩,b,u⟩
    exact ⟨r,m,b,u⟩
  rintro ⟨r,m,b,u⟩
  exact ⟨r,⟨m,absent h m b p,backward.mpr ⟨_,t,u⟩⟩,b,u⟩

theorem prices (h : Split d e l) :
    2^d-1 ≤ (left d e l).length ∧ 2^e-1 ≤ (right d e l).length := by
  exact ⟨by simpa using Rectangle.oneGroup (firstAxis h zeros),
    by simpa using Rectangle.oneGroup (secondAxis h)⟩

end Pinwheel.Collective.Axes
