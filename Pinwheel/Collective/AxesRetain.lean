import Pinwheel.Collective.AxesSaturation

/-! At equality no left high can ever disappear when the first block is held fixed and the second leaves zero. -/
namespace Pinwheel.Collective.Axes

open Rectangle (Label Box Board dot sum size mass whole matrix votes hits active Correct)
variable {n d e : Nat} {x z y u v : Label} {l : List Box} {r q : Box}

theorem retain (h : Split d e l) (u : l.length ≤ 2^d-1+(2^e-1))
    (a : x.length = d) (p : z.length = e) (m : r ∈ l) (k : r.a (x++zero e) = true) :
    r.a (x++z) = true := by
  have t := ((saturated h u).2 _ m).resolve_right (by rw [noBack h m k a]; decide)
  have w : r ∈ left d e l := List.mem_filter.mpr ⟨m,t⟩
  obtain ⟨y,b,v⟩ := forward.mp t
  have A : active l (x++z) (y++zero e) = true := by
    rw [h.first _ _ _ a p b,←h.first x (zero e) y a zeros b]
    exact List.any_eq_true.mpr ⟨r,m,by simp [Box.holds,k,v]⟩
  obtain ⟨q,j,c⟩ := List.any_eq_true.mp A
  simp only [Box.holds,Bool.and_eq_true] at c
  have f : q ∈ left d e l := List.mem_filter.mpr ⟨j,forward.mpr ⟨_,b,c.2⟩⟩
  have eq := forced (covered h u p a b) w f (by simp [Box.holds,lift,k,v])
    (by simp [Box.holds,lift,c.1,c.2])
  exact eq.symm ▸ c.1

end Pinwheel.Collective.Axes
