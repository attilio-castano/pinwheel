import Pinwheel.Collective.HallMarket

/-! Weak duality for arbitrary interests. Every feasible assignment
leaves at least the shortage on every subset of requesters. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}

theorem mono (sub : ∀ i, i < n → x i → y i) : hits x n ≤ hits y n := by
  induction n
  · exact Nat.le_refl _
  rename_i n ih
  have prior := ih (fun _ lt => sub _ (by omega))
  have h := sub n (by omega)
  rw [hits,hits,Pooling.bit,Pooling.bit]
  grind

theorem split (sub : ∀ i, i < n → a i → both x p i) :
    hits a n + hits (both (remove x a) p) n = hits (both x p) n := by
  induction n
  · rfl
  rename_i n ih
  have prior := ih (fun _ lt => sub _ (by omega))
  have h := sub n (by omega)
  rw [hits,hits,hits]
  simp only [both,remove,Pooling.bit] at h prior ⊢
  grind

theorem Cut.bound (cut : Cut bs p w) (ok : Feasible n x bs rows) :
    filled n rows + w ≤ capacity bs + hits (both x p) n := by
  induction cut generalizing x rows
  · cases rows
    · exact Nat.zero_le _
    exact False.elim ok
  · rename_i bs p w b inner ih
    cases rows
    · exact False.elim ok
    rename_i a rest
    obtain ⟨_,fit,tail⟩ := ok
    have le := ih tail
    have more : hits (both (remove x a) p) n ≤ hits (both x p) n :=
      mono (fun _ _ h => ⟨h.1.1,h.2⟩)
    simp only [filled,capacity,List.map_cons,List.sum_cons] at le ⊢
    omega
  rename_i bs p w b inner ih
  cases rows
  · exact False.elim ok
  rename_i a rest
  obtain ⟨valid,_,tail⟩ := ok
  have le := ih tail
  have sub (i) (_ : i < n) (hit : a i) : both x (either b.wants p) i :=
    ⟨(valid _ hit).2.1,Or.inl (valid _ hit).2.2⟩
  have used := split sub
  have more : hits (both (remove x a) p) n ≤ hits (both (remove x a) (either b.wants p)) n :=
    mono (fun _ _ h => ⟨h.1,Or.inr h.2⟩)
  simp only [filled,capacity,List.map_cons,List.sum_cons] at le ⊢
  omega

end Pinwheel.Collective.Hall
