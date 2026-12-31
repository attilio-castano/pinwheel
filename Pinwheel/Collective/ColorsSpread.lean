import Pinwheel.Collective.ColorsWitness

/-! Before the only collision we can force one extra turn by adding
at most two items. Repeat while at least one item is still missing. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
variable {is js : List (Fin n)}

theorem offerAppend (is js : List (Fin n)) :
    offer (is++js) = unite (offer is) (offer js) := by
  funext i
  simp [offer,unite]

theorem incomplete (le : is.length < n) : offer is ≠ full := by
  intro eq
  have sub : List.finRange n ⊆ is := by
    intro i _
    have h := congrFun eq i
    simpa [offer,full] using h
  have := (List.nodup_finRange _).length_le_of_subset sub
  simp at this
  omega

theorem Selective.bad (h : Selective k w) (x : SetOf n) :
    ¬Preserves k w x (List.finRange n) := by
  have eq : unite x (offer (List.finRange n)) = full := by
    funext i
    simp [unite,offer,full,List.mem_finRange]
  intro yes
  obtain ⟨ok,_⟩ := yes
  rw [eq] at ok
  obtain ⟨i,j,a,b,c,e⟩ := h.1
  exact c (ok.distinct i j a b e)

theorem climb (hk : 3 ≤ k) (h : Selective k w) (room : 2*m < n) :
    ∃ is : List (Fin n), is.length ≤ 2*m ∧ turns k w empty + m ≤ turns k w (offer is) := by
  induction m
  · exact ⟨[],by simp,Nat.le_refl _⟩
  rename_i m ih
  obtain ⟨is,le,bound⟩ := ih (by omega)
  obtain ⟨js,_,short,bad⟩ := witness hk (h.bad (offer is))
  have len : (is++js).length ≤ 2*(m+1) := by rw [List.length_append]; omega
  have ok := h.2 _ (incomplete (Nat.lt_of_le_of_lt len room))
  refine ⟨is++js,len,?_⟩
  rw [offerAppend] at ok ⊢
  have ne : turns k w (unite (offer is) (offer js)) ≠ turns k w (offer is) :=
    fun eq => bad ⟨ok,eq⟩
  have := turnsMore k w (offer is) (offer js)
  omega

theorem spread (hk : 3 ≤ k) (h : Selective k w) (hn : 0 < n) :
    ∃ x, x ≠ full ∧ total k (read w empty) + (n-1)/2 ≤ total k (read w x) := by
  obtain ⟨is,len,gain⟩ := climb hk h (m := (n-1)/2) (by omega)
  have ne : offer is ≠ full := incomplete (by omega)
  have e : (empty : SetOf n) ≠ full := incomplete (is := []) hn
  refine ⟨offer is,ne,?_⟩
  rw [budget hk (h.2 _ e),budget hk (h.2 _ ne),width,width]
  unfold turns at gain
  omega

end Pinwheel.Collective.Colors
