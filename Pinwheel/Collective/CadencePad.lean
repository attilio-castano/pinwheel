import Pinwheel.Collective.CadenceDrain

/-! An open suffix equal to the largest period clears both phase and timing residue. -/
namespace Pinwheel.Collective.Cadence

open Program.StreamingReady Pipeline Cycle Feedback
open Feedback.Drain (Fell Idle)
open Histogram (marker Silent)
open Stages

variable {a f t i j k m n q δ : Nat} {p : Program} {h : Execution a p}
variable {d : Profile} {u v w : List Bool}
open Blocks

def Padded (k : Nat) (w : List Bool) := ∃ v, w = v ++ off k

theorem Padded.shorter (pad : Padded k w) (le : j ≤ k) : Padded j w := by
  obtain ⟨v,rfl⟩ := pad
  refine ⟨v++off (k-j),?_⟩
  rw [List.append_assoc,off,off,off,List.replicate_append_replicate,Nat.sub_add_cancel le]

theorem blanks (ok : Packed m j u (off k)) : u = off (m*k) := by
  induction k generalizing u
  · simp [off] at ok ⊢
    cases ok
    rfl
  rename_i k ih
  rw [off,List.replicate_succ] at ok
  cases ok
  rename_i first rest
  have b := first.2.2
  simp at b
  rw [b,ih rest,Nat.mul_succ,Nat.add_comm,off,off,off,List.replicate_append_replicate]

theorem suffix (ok : Packed m j u (v++off k)) : Padded (m*k) u := by
  induction v generalizing u
  · exact ⟨[],(blanks ok).trans (List.nil_append _).symm⟩
  rename_i b v ih
  rw [List.cons_append] at ok
  cases ok
  rename_i rest
  obtain ⟨x,hx⟩ := ih rest
  rw [hx,← List.append_assoc]
  exact ⟨_,rfl⟩

theorem Padded.clear (pad : Padded k w) (pos : 0 < k) : act k w 0 = 0 := by
  obtain ⟨v,rfl⟩ := pad
  rw [Cycle.append,Cycle.wait]
  exact Nat.sub_eq_zero_of_le (Nat.le_of_lt (Cycle.closed v pos))

theorem Padded.spare (pad : Padded k w) (pos : 0 < k) (size : w.length ≤ k*n) :
    hits k 0 w < n := by
  obtain ⟨v,rfl⟩ := pad
  have eq := Blocks.quiet (w := off k) (q := act k v 0) k (fun _ _ _ => by simp [off,List.getElem?_replicate])
  rw [hits_append,eq.1,Nat.add_zero]
  apply Cycle.spare pos
  simp [off] at size
  unfold Enough
  rw [Nat.mul_comm n]
  omega

end Pinwheel.Collective.Cadence
