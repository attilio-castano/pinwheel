import Pinwheel.Collective.CoincidenceColumns

/-! Every pair of listeners has a left question which is either constant true or a union of column products. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot Spans All Eligible Wired)
variable {n w m : Nat} {x y : Label} {r q : Box} {b : Banks} {bs : List Banks}
  {fs : List (Label → Bool)} {f h p v u : Label → Bool}

def Coded (n : Nat) (fs : List (Label → Bool)) (b : Banks) :=
  Wired n fs b.first ∧ Wired n fs b.last

theorem shared (a : Eligible n fs f) (d : Eligible n fs h) :
    All n (meet f h) ∨ Spans n (freedom fs) (meet f h) := by
  rcases a.union with v|v <;> rcases d.union with u|u
  · exact .inl fun y t => by simp [meet,v y t,u y t]
  all_goals right; intro x c r; rw [meet,Bool.and_eq_true] at r
  · obtain ⟨p,e,s,k⟩ := u _ c r.2
    exact ⟨p,singleton e,s,fun y w h => by simp [meet,v y w,k y w h]⟩
  · obtain ⟨p,e,s,k⟩ := v _ c r.1
    exact ⟨p,singleton e,s,fun y w h => by simp [meet,u y w,k y w h]⟩
  obtain ⟨p,e,s,k⟩ := v _ c r.1
  obtain ⟨q,t,a,g⟩ := u _ c r.2
  refine ⟨meet p q,pair e t,by simp [meet,s,a],?_⟩
  intro y w h
  rw [meet,Bool.and_eq_true] at h
  simp [meet,k y w h.1,g y w h.2]

theorem coverage (s : Coded n fs b) (e : r ∈ pairs b) :
    All n r.a ∨ Spans n (freedom fs) r.a := by
  obtain ⟨p,u,t⟩ := List.mem_flatMap.mp e
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp t
  exact shared (s.1 _ u) (s.2 _ h)

theorem span (s : Coded n fs b) : Rectangle.Supported n (atoms fs) (pairs b) := by
  intro r e _ _ _ x c h
  rcases coverage s e with w|w
  · exact ⟨_,List.mem_cons_self,rfl,fun y p _ => w y p⟩
  obtain ⟨p,t,g,d⟩ := w _ c h
  exact ⟨p,List.mem_cons_of_mem _ t,g,d⟩

end Pinwheel.Collective.Coincidence
