import Pinwheel.Collective.FiveRows

/-! A permutation of the five indexed entries gives an ordinary
state update and a measured fee table with zero offset. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback

variable {n : Nat} {x y : SetOf n} {c : Int} {w : Word n}
variable {f g : Op} {a b : Fee} {h : SetOf n → Op} {p q : SetOf n → Fee}

open Feedback.Index
open Feedback.Rate (wide)

variable {v : List Bool} {k : Nat → Nat} {xs : List Nat} {i j : Nat}

theorem uniqueInput (inj : (xs.map k).Nodup) (a : i ∈ xs) (b : j ∈ xs)
    (eq : k i = k j) : i = j := by
  induction xs
  · simp at a
  rename_i x xs ih
  rw [List.map_cons,List.nodup_cons] at inj
  rcases List.mem_cons.mp a with rfl | hi
  · rcases List.mem_cons.mp b with rfl | hj
    · rfl
    exact (inj.1 (List.mem_map.mpr ⟨_,hj,eq.symm⟩)).elim
  rcases List.mem_cons.mp b with rfl | hj
  · exact (inj.1 (List.mem_map.mpr ⟨_,hi,eq⟩)).elim
  exact ih inj.2 hi hj

theorem measured (ok : (action v wide).Perm wide) :
    ∃ f : Op, Function.Injective f ∧ Pays v f (Fee.ofWord v) (fun _ => 0) := by
  have small (i : Digit) : arrive v i.val < 5 :=
    List.mem_range.mp (ok.mem_iff.mp (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩))
  let f : Op := fun i => ⟨_,small i⟩
  refine ⟨f,?_,Pays.measured ?_⟩
  · intro i j e
    have nd := ok.symm.nodup (by decide : wide.Nodup)
    exact Fin.ext (uniqueInput nd (List.mem_range.mpr i.isLt) (List.mem_range.mpr j.isLt)
      (congrArg Fin.val e))
  intro q
  rw [← represented q,← (advance v (show q.val < 36 by omega)).2]
  exact represented (f q)

theorem real (ok : Returns w) :
    ∃ h, Reversible h ∧ Program h (fun x => Fee.ofWord (send w x)) := by
  obtain ⟨h,good⟩ := Classical.axiomOfChoice (fun x => measured (ok x))
  exact ⟨h,fun x => (good x).1,w,fun _ => 0,fun x => (good x).2⟩

theorem cost (ok : Returns w) (x : SetOf n) :
    (Fee.ofWord (send w x)).sum true = (price w x : Int) := by
  obtain ⟨_,_,q⟩ := measured (ok x)
  simpa [price] using (Choice.total_price q true).symm

end Pinwheel.Collective.Five
