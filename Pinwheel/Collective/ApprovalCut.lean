import Pinwheel.Collective.ApprovalPair

/-! Delete any one position from a seven-bit stream. Preserve
intersection and the exact readout when the deleted position is dark. -/
namespace Pinwheel.Collective.Triangle.Approval

variable {p q : Side} {d : Nat → Bool} {m n u x y : Mask} {a a' b c : M} {i : Slot}

abbrev Seven := BitVec 7
abbrev Pos := Fin 7

def cut (j : Pos) (z : Seven) : Mask := (z.rotateRight (j.val+1)).setWidth 6

variable {j : Pos} {v w : Seven}

theorem cutAnd (j : Pos) (v w : Seven) : cut j (v &&& w) = cut j v &&& cut j w := by
  unfold cut
  rw [← BitVec.setWidth_and]
  apply congrArg (BitVec.setWidth 6)
  apply BitVec.eq_of_getElem_eq
  intro k hk
  simp only [BitVec.getElem_and, BitVec.getElem_rotateRight]
  split <;> simp

theorem visible (x y : Seven) (i : Pos) : atBit (x &&& y) i = (atBit x i && atBit y i) := by
  simp [atBit]

theorem cover : ∀ x : Seven, (∀ i, atBit x i) → x = 127 := by
  decide +kernel

theorem puncture : ∀ (x : Seven) (i : Pos), weight (cut i x) + (atBit x i).toNat = pop x := by
  decide +kernel

theorem cutOff (off : ¬atBit v j) (w : Seven) :
    weight (cut j v &&& cut j w) = pop (v &&& w) := by
  rw [← cutAnd, ← puncture _ j, visible, Bool.eq_false_iff.mpr off]
  rfl

theorem oneOff (v : Seven) (j : Pos) (off : ¬atBit v j) (high : 6 ≤ pop v)
    (w : Seven) : pop (v &&& w) + (atBit w j).toNat = pop w := by
  have size := puncture v j
  rw [Bool.eq_false_iff.mpr off, Bool.toNat_false] at size
  have full := weightMax (cut j v) (by have := maxWeight (cut j v); omega)
  rw [← cutOff off, full, show ∀ x : Mask, 63 &&& x = x by decide +kernel]
  exact puncture w j

end Pinwheel.Collective.Triangle.Approval
