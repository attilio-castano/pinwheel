import Pinwheel.Collective.PointerBatch

/-! Assign numerical addresses in lexicographic order, starting with the label 0000011111. -/
namespace Pinwheel.Collective.Pointer

open Rounds (fact)

variable {m n k q d b i : Nat}

open Layers

theorem fits (x : Fin 252) : x.val < (layer 10).length := by
  rw [ten]
  exact x.isLt

def label (x : Fin 252) : Word := (layer 10)[x.val]'(fits x)
def code (x : Fin 252) := bits (label x)
def positions := List.range 10

theorem separateLabel : Function.Injective label := by
  intro x y eq
  have distinct := List.pairwise_iff_getElem.mp (layer_unique 10)
  apply Fin.ext
  have a : ¬ x.val < y.val := fun lt => distinct _ _ (fits x) (fits y) lt eq
  have c : ¬ y.val < x.val := fun lt => distinct _ _ (fits y) (fits x) lt eq.symm
  omega

theorem legal : Handoff.Distinct code (List.finRange 252) positions := by
  intro x _ y _ agree
  exact separateLabel (distinct 10 (label x) (List.getElem_mem (fits x))
    (label y) (List.getElem_mem (fits y)) agree)

theorem impossible : ¬Nonempty (Fixed code positions 16 (4*6115)) := by
  rintro ⟨z⟩
  have := panel legal z
  omega

end Pinwheel.Collective.Pointer
