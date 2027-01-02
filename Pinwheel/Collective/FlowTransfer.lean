import Pinwheel.Collective.RankClock

/-! The endpoints of a transfer. Both the scheduled and simultaneous
implementations start with a given count and can stop driving. -/
namespace Pinwheel.Collective.Flow.Signal

open Program.StreamingReady Pipeline
open Rank (Rest)

variable {a t i : Nat} {p : Program} {h : Execution a p}

structure Accepted (h : Execution a p) (f n : Nat) : Prop where
  cmd : (h.input f).command = 3
  ok : (h.state f).canStart (h.input f)
  size : (h.input f).startCount.toNat = n

theorem silent (r : Rest (h.state t)) (idle : p.idle = {})
    (no : ∀ j ≥ t, (h.input j).command ≠ 3) (lo : t ≤ i) : (h.state i).pins = {} := by
  have u := (Rank.parked r idle no (i-t)).2
  rwa [Nat.add_sub_of_le lo] at u

end Pinwheel.Collective.Flow.Signal
