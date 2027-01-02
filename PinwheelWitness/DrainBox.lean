import Pinwheel.Collective.DrainKey
import PinwheelWitness.Drain
import Lean

/-! Build a small lookup table for the observed times. Overlapping
entries may overwrite each other here. The kernel checks every
read against the original class, even for overwritten cells. -/
namespace Pinwheel.Collective.Feedback.Drain

private def fill : Nat := Id.run do
  let mut cells := Array.replicate (60*72) 0
  for i in List.finRange 36 do
    for l in [1:10] do
      for r in [1:6] do
        let (x,y) := time i l r
        cells := cells.set! (72*x+y) (key i)
  return cells.foldr (fun k head => k + (head <<< 4)) 0

elab "drainKeys%" : term => return Lean.mkRawNatLit fill

private def cells : Nat := drainKeys%
def box (x y : Nat) := (cells >>> (4*(72*x+y))) % 16

set_option maxRecDepth 8000 in
theorem fitted : Fits box := by
  unfold Fits
  decide +kernel

theorem classification (xs : List Row) : Readable xs ↔ Separate xs :=
  readable correct fitted

theorem maximum :
    (Readable full ∧ full.Nodup ∧ full.length = 12) ∧
    ∀ xs, Readable xs → xs.Nodup → xs.length ≤ 12 :=
  ⟨⟨(classification full).mpr panel.1, panel.2.1, panel.2.2.1⟩, fun _ => bound⟩

theorem read (i : Row) {l r : Nat} (mem : i ∈ full) (lo : 1 ≤ l) (hi : 1 ≤ r) :
    both ⟨Index.entry i.val,l,r⟩ (time i l r).1 (time i l r).2 ∧
    decode box full (time i l r).1 (time i l r).2 = some (i,l,r) :=
  ⟨predicts correct i lo hi, decode_time correct fitted panel.1 mem lo hi⟩

end Pinwheel.Collective.Feedback.Drain
