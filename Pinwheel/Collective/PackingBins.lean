import Pinwheel.Collective.PackingItems

/-! Between successive simultaneous grants the extra charges fit in at most two bins. -/
namespace Pinwheel.Collective.Packing

open Cycle Stages Cadence Repair

variable {L d x y z j m n : Nat} {e : Nat → Nat} {s t r D : List Nat}
  {w : List Bool} {bs cs : List (List Nat)}

theorem Basis.split (h : Basis D L e) (valid : s ⊆ D) (slack : price e s < L+s.length) :
    ∃ u v, s.Perm (u++v) ∧ price e u < L ∧ price e v < L := by
  induction s
  · exact ⟨[],[],.refl _,h.whole,h.whole⟩
  rename_i d s ih
  obtain ⟨hd,hs⟩ := List.cons_subset.mp valid
  have cost := h.large _ hd
  have tail := h.floor hs
  rw [cons,List.length_cons] at slack
  by_cases big : L ≤ 2*e d
  · exact ⟨[d],s,.refl _,by simpa using h.small _ hd,by omega⟩
  obtain ⟨u,v,p,one,two⟩ := ih hs (by omega)
  have eq := reorder (e := e) p
  rw [append] at eq
  by_cases fits : e d + price e u < L
  · exact ⟨d::u,v,.cons d p,by rw [cons]; exact fits,two⟩
  exact ⟨d::v,u,.cons d (p.trans List.perm_append_comm),by rw [cons]; omega,one⟩

theorem openRoom (strict : L*n < x)
    (div : L ∣ x+j) : L*(n+1) ≤ x+j ∧ (L ≤ j → L*(n+2) ≤ x+j) := by
  obtain ⟨y,eq⟩ := div
  rw [eq]
  constructor
  · apply Nat.mul_le_mul_left
    exact Nat.lt_of_mul_lt_mul_left (a := L) (by omega)
  intro le
  apply Nat.mul_le_mul_left
  apply Nat.lt_of_mul_lt_mul_left (a := L)
  rw [Nat.mul_succ]
  omega

theorem Fits.add (a : Fits L e bs) (b : Fits L e cs) : Fits L e (bs++cs) := by
  intro s mem
  rcases List.mem_append.mp mem with one|two
  · exact a _ one
  exact b _ two

theorem Basis.store (h : Basis D L e) (valid : r ⊆ D) (slack : price e r < L+r.length)
    (fit : Fits L e bs) (room : L*bs.length ≤ x) (more : r ≠ [] → L*bs.length < x)
    (div : L ∣ x + price e r) :
    ∃ cs, (bs.flatten++r).Perm cs.flatten ∧ Fits L e cs ∧ L*cs.length ≤ x + price e r := by
  by_cases empty : r = []
  · subst r
    exact ⟨bs,by simp,fit,by simpa using room⟩
  have inc := openRoom (more empty) div
  by_cases one : price e r < L
  · refine ⟨bs++[r],by simp,fit.add ?_,by simpa using inc.1⟩
    simpa [Fits] using one
  obtain ⟨u,v,perm,a,b⟩ := h.split valid slack
  refine ⟨bs++[u,v],?_,fit.add ?_,?_⟩
  · simpa using perm.append_left bs.flatten
  · simpa [Fits] using And.intro a b
  simpa using inc.2 (by omega)

end Pinwheel.Collective.Packing
