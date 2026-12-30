import Pinwheel.Collective.DrainAlias
import Pinwheel.Collective.ChoiceRead
import PinwheelWitness.DrainBox

/-! Discharge the finite hypotheses of the common-budget and
closed-program timing theorems against the kernel-checked box. -/
namespace Pinwheel.Collective.Feedback

open Drain Cycle Program.StreamingReady PairClock

set_option maxRecDepth 8000 in
theorem Drain.allCases : ∀ i, Checked i := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem Drain.distinct : ∀ i j : Row, Index.entry i.val = Index.entry j.val → i = j := by
  decide +kernel

theorem Drain.fixedLimit (xs : List Row) : Known xs ↔ Separate xs := by
  exact price correct fitted allCases

theorem Drain.inputs : Function.Injective sample := by
  intro i j same
  apply distinct i j
  rw [← (fixed allCases i).2.1,← (fixed allCases j).2.1,same]

namespace Choice.Command

theorem timestamps {α : Type} {n b j t a : Nat} {p d : Program} {h : Pair a p d}
    (one : α) (others : List α) (ds : List (Command α n b j))
    (cfg : Config p d) (left : Armed c h.left t 0) (right : Armed e h.right t 0)
    (go : Wired h t true) (line : Symbols h (t+4) (data one others ds))
    (cl : (h.left.state (t+2)).remaining.toNat = credits ds false)
    (er : (h.right.state (t+2)).remaining.toNat = credits ds true)
    (idle : Clear h (endTime ds t) (deadline ds)) : Result one others ds box h t := by
  exact runProgram one others ds correct fitted cfg left right go line cl er idle

end Choice.Command

end Pinwheel.Collective.Feedback
