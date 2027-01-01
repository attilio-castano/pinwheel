import Pinwheel.Collective.CancelCode
import Pinwheel.Collective.PointerSwap

/-! A distinct ordering for every factorial digit, using the same finite table construction as the handoff comparison. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

variable [DecidableEq ι]

open Rounds (fact)
open Pointer (permute choices positive)

def ranking (xs : List ι) (id : Fin (fact xs.length)) :=
  List.ofFn fun i => xs.get (permute _ id i)

omit [DecidableEq ι] in
theorem permuteList (nod : xs.Nodup) (sub : xs ⊆ ys) (eq : xs.length = ys.length) :
    ys.Perm xs := by
  classical
  induction xs generalizing ys
  · have h := List.eq_nil_of_length_eq_zero eq.symm
    simp [h]
  rename_i x xs ih
  obtain ⟨a,b⟩ := List.nodup_cons.mp nod
  have m := sub (show x ∈ x::xs from .head _)
  apply (List.perm_cons_erase m).trans
  apply List.Perm.cons
  apply ih b
  · intro j h
    exact (List.mem_erase_of_ne (by grind : j ≠ x)).mpr (sub (.tail _ h))
  rw [List.length_erase_of_mem m,←eq,List.length_cons,Nat.add_sub_cancel]

omit [DecidableEq ι] in
theorem ranking_perm (nod : xs.Nodup) (id : Fin (fact xs.length)) :
    (ranking xs id).Perm xs := by
  apply permuteList nod
  · intro i h
    obtain ⟨k,rfl⟩ := List.get_of_mem h
    obtain ⟨j,e⟩ := Pointer.onto _ id k
    exact List.mem_ofFn.mpr ⟨j,congrArg xs.get e⟩
  exact List.length_ofFn.symm

omit [DecidableEq ι] in
theorem ranking_inj (nod : xs.Nodup) : Function.Injective (ranking xs) := by
  classical
  intro a b eq
  apply Pointer.perm_inj _
  funext i
  have same := congrArg (fun ys : List ι => ys[i.val]?) eq
  have e : xs.get (permute _ a i) = xs.get (permute _ b i) := by
    simpa [ranking,List.getElem?_ofFn,i.isLt] using same
  apply Fin.ext
  have j := congrArg (fun x => xs.idxOf x) e
  simpa [nod.idxOf_getElem] using j

end Pinwheel.Collective.Cancel
