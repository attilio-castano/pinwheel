import Pinwheel.Collective.TriangleAlgebra

/-! The six coordinates in a putative short code. An invertible
first input tests the other two masks on a Boolean subcube. -/
namespace Pinwheel.Collective.Triangle

abbrev Mask := BitVec 6
abbrev Slot := Fin 6
abbrev Side := M → Mask

def slots := List.finRange 6
def bit (x : Mask) (i : Slot) := x[i.val]
def weight (x : Mask) : Nat := slots.countP (bit x)
def odd (n : Nat) := n % 2 == 1
def parity (x : Mask) := odd (weight x)
def single (i : Slot) : Mask := 1#6 <<< i.val
def masks : List Mask := (List.finRange 64).map BitVec.ofFin
def cube (x : Mask) := masks.filter fun y => x &&& y == y
def large (x : Mask) := (cube x).filter fun y => decide (4 ≤ weight y)
def heavy := masks.filter fun y => decide (5 ≤ weight y)

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem allMasks : ∀ m, m ∈ masks := by
  decide +kernel

theorem once : masks.Nodup := by
  decide +kernel

theorem volume : ∀ m, (cube m).length = 2^weight m := by
  decide +kernel

theorem maxWeight : ∀ m, weight m ≤ 6 := by
  decide +kernel

theorem weightMax : ∀ x, weight x = 6 → x = 63 := by
  decide +kernel

theorem volumeFive : ∀ m, weight m = 5 → (large m).length = 6 := by
  decide +kernel

theorem few : heavy.length = 7 := by
  decide +kernel

theorem unitProj : ∀ m i, m &&& single i = if bit m i then single i else 0 := by
  decide +kernel

theorem read : ∀ i, parity (single i) ∧ bit (single i) i := by
  decide +kernel

theorem five : ∀ m z, weight m = 5 → 5 ≤ weight z → 4 ≤ weight (m &&& z) := by
  decide +kernel

theorem singleWeight : ∀ i, weight (single i) = 1 := by
  decide +kernel

theorem plusOne : ∀ x i, ¬bit x i → weight (x ^^^ single i) = weight x + 1 := by
  decide +kernel

theorem zeroSize : ∀ x, weight x = 0 → x = 0 := by
  decide +kernel

theorem noMiddle : ∀ m, weight m = 5 → ∀ x ∈ large m, weight x = 4 ∨ x = m := by
  decide +kernel

end Pinwheel.Collective.Triangle
