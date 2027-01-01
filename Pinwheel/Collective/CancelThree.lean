import Pinwheel.Collective.CancelEdge

/-! Three-element tests certify correctness on every subset. A sharp lower bound uses only those tests. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}

theorem Small.short (h : Small [] xs) (nod : xs.Nodup) : xs.length ≤ 1 := by
  match xs with
  | [] | [_] => simp
  | a::b::tail => ?_
  have d := h [a,b] (by simp) (by simp at nod; simp [nod]) (by simp)
  simp [correct,run] at d

theorem Small.count (h : Small w xs) (nod : xs.Nodup) : (run w xs).length = xs.length % 2 := by
  induction w generalizing xs
  · have := h.short nod
    rw [run]
    omega
  rename_i u w ih
  have d : (stage u xs).Nodup := List.filter_sublist.nodup nod
  have a := ih (h.tail (shrinks u xs) (safe u xs)) d
  rw [run,a]
  rcases h.split with q|⟨x,y,e⟩
  · rw [fixed q]
  have := e.cost nod
  omega

theorem three : Small w xs ↔ ∀ ys ⊆ xs, ys.Nodup → correct w ys := by
  constructor
  · intro h ys sub nod
    rw [correct,List.eq_nil_iff_length_eq_zero,(h.restrict sub).count nod]
  exact fun h ys sub nod _ => h ys sub nod

theorem Small.lower (h : Small w xs) (nod : xs.Nodup) : xs.length ≤ w.length+1 := by
  classical
  induction w generalizing xs
  · exact h.short nod
  rename_i u w ih
  rw [List.length_cons]
  rcases h.split with q|⟨x,y,e⟩
  · exact Nat.le_succ_of_le (ih (h.tail (List.Subset.refl _) q) nod)
  have ind : quiet u (xs.erase x) := e.omit List.erase_subset (.inl nod.not_mem_erase)
  have cut := ih (h.tail List.erase_subset ind) (nod.erase x)
  rw [List.length_erase_of_mem e.a] at cut
  omega

theorem Small.first (h : Small (u::w) xs) (nod : xs.Nodup) (sharp : xs.length = w.length+2) :
    ∃ x y, Edge u xs x y := by
  rcases h.split with q|e
  · have small := (h.tail (List.Subset.refl _) q).lower nod
    omega
  exact e

end Pinwheel.Collective.Cancel
