import Pinwheel.Collective.CoincidenceToken

/-! Fix the block to its requested word, fill earlier positions with the opposite tag and later ones with the tag. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Eligible Spans All chunk)
open Layers (cube member)
variable {s d k n p m : Nat} {x y : Label} {ds : List Nat} {fs : List (Label → Bool)}
variable {i j : Token} {is : List Token}

theorem lengthWord (h : valid n i) : (word n i).length = n := by
  simp only [word,List.length_append,List.length_replicate]
  exact Nat.add_sub_of_le h.2

theorem asked : queryBit i (word n i) = true := by
  have c := List.drop_left (l₁:=List.replicate i.atBit (!tag i))
    (l₂:=i.value ++ List.replicate (n-(i.atBit+i.value.length)) (tag i))
  rw [List.length_replicate] at c
  rw [queryBit,word,chunk,List.append_assoc,c,List.take_left,beq_iff_eq]

theorem first (h : valid n i) (a : queryBit i x = true) : x[i.atBit]? = some (tag i) := by
  rw [queryBit,chunk,beq_iff_eq] at a
  have e := congrArg (fun xs : Label => xs[0]?) a
  simp only [List.getElem?_take,h.1,if_true,List.getElem?_drop,Nat.add_zero] at e
  rw [e,tag]
  have v := h.1
  generalize i.value = xs at v ⊢
  cases xs with
  | nil => simp at v
  | cons b bs => rfl

theorem before (a : k < i.atBit) : (word n i)[k]? = some (!tag i) := by
  rw [word,List.append_assoc,List.getElem?_append_left (by simpa using a),
    List.getElem?_replicate,if_pos a]

theorem beyond (h : i.atBit+i.value.length ≤ k) (a : k < n) :
    (word n i)[k]? = some (tag i) := by
  rw [word,List.getElem?_append_right (by simpa using h),List.getElem?_replicate,
    List.length_append,List.length_replicate,if_pos (by omega)]

end Pinwheel.Collective.Coincidence
