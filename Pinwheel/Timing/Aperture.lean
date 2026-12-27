import Pinwheel.Timing.Boundary

/-! Connect timing measurements to a peripheral sampled on either of
two core edges. Times use a common signed integer unit. For each pair
of paths let m.hold be the input hold slack with zero external minimum,
and m.setup the sum of outbound and inbound setup slacks with their
given maximum budgets. Subtracting this sum from the sum of the two
periods less the two budgets gives the on-chip time in the loop.

The delay runs from the macro's protocol clock output to its data input.
The earliest subsequent change is relative to the original core edge.
Peer behavior and the analog sampling model remain assumptions. -/

namespace Pinwheel.Timing.Aperture

open Pinwheel.Timing.Closure Pinwheel.Timing.Boundary

def stable (m : Margin) (base t delay change : Int) (guard : Nat) : Prop :=
  base - m.setup + delay + guard + guard ≤ t ∧ t + guard ≤ change + m.hold

/-- Exact limits over all times in a closed sampling interval. Reserve
one guard on each setup leg and one at the input hold check. -/
theorem interval (head : Margin) (tail : List Margin)
    (base first last delay change : Int) (guard : Nat) (ordered : first ≤ last) :
    (∀ m ∈ head :: tail, ∀ t, first ≤ t → t ≤ last → stable m base t delay change guard) ↔
    delay + guard + guard ≤ first - base + (worst head tail).setup ∧
      last - (worst head tail).hold + guard ≤ change := by
  have reduced := worst_spec head tail ⟨change - last - guard, base + delay + guard + guard - first⟩ 0
  refine Iff.trans ?_ (Iff.trans reduced.symm ?_)
  all_goals simp only [stable, Margin.Meets, shift]
  · refine forall_congr' fun m => forall_congr' fun _ => ?_
    refine ⟨fun h => ?_, fun h t ht hl => ?_⟩
    · have early := (h first (Int.le_refl _) ordered).1
      have late := (h last ordered (Int.le_refl _)).2
      omega
    · omega
  · omega

end Pinwheel.Timing.Aperture
