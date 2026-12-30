import Pinwheel.Collective.PairsConvex

/-! Attain the bound by the strided division of the inputs among
phases. Includes zero-sized batches when the horizon exceeds d. -/
namespace Pinwheel.Collective.Pairs

open Concept Crossing Classical

variable {G : Type} {d h j : Nat}

def qty (d : Nat) (j : Fin h) := d/h + if j.val < d%h then 1 else 0

theorem row (j : Fin h) (k : Nat) : k < qty d j ↔ j.val+h*k < d := by
  have eq := Nat.mod_add_div d h
  have cap := j.isLt
  have pos := Nat.mod_lt d (show 0 < h by omega)
  unfold qty
  rcases Nat.lt_trichotomy k (d/h) with lt|same|gt
  · have small := Nat.mul_le_mul_left h lt
    rw [Nat.mul_succ] at small
    split <;> omega
  · subst k; split <;> omega
  have big := Nat.mul_le_mul_left h gt
  rw [Nat.mul_succ] at big
  split <;> omega

theorem distribute (pos : 0 < h) (d : Nat) : ∃ p : Parts d h, p.size = qty d := by
  let item (j : Fin h) (x : Fin (qty d j)) : Fin d := ⟨_, (row _ _).mp x.isLt⟩
  refine ⟨⟨qty d,item,?_,?_,?_⟩,rfl⟩
  · intro j x y eq
    have a : j.val+h*x.val = j.val+h*y.val := congrArg Fin.val eq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel a))
  · intro j k x y eq
    have a : (j.val+h*x.val)%h = (k.val+h*y.val)%h := congrArg (fun v => v.val%h) eq
    rwa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt k.isLt,← Fin.ext_iff] at a
  intro i
  let j : Fin h := ⟨i.val%h,Nat.mod_lt _ pos⟩
  have fit : i.val/h < qty d j := (row _ _).mpr (by
    change i.val%h+h*(i.val/h) < d
    rw [Nat.mod_add_div]; exact i.isLt)
  exact ⟨j,⟨_,fit⟩,Fin.ext (Nat.mod_add_div _ _)⟩

theorem budget (pos : 0 < h) (d : Nat) :
    ∃ p : Parts d h, (∀ j, p.size j ≤ peak d h) ∧
      total (fun j => debit (p.size j)) = minimum d h := by
  obtain ⟨p,eq⟩ := distribute pos d
  refine ⟨p,?_,(p.balanced ?_).symm⟩
  · intro j; rw [eq,qty,peak]; split <;> split <;> omega
  intro j
  rw [eq,qty]
  split <;> omega

end Pinwheel.Collective.Pairs
