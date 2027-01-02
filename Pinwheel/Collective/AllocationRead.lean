import Pinwheel.Collective.AllocationPort

/-! Only the ordinary host replies are needed for each requester's
allocation. One previous award travels with each outgoing request. -/
namespace Pinwheel.Collective.Allocation

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Stream}
variable {v : Fin 3} {lag : Lag}
variable {x y a b : Line} {w : Stream} {bid : Bid}
open Alternate (Served Source released high Closed returned)
variable {s : Source bus} {rx : Bool}

structure Receives (s : Source bus) (claim : Chip bus) (t n r : Nat) : Prop where
  closed : Closed s (t-7+12*(n+1)) r
  wire : ∃ lag, ∀ i, t ≤ i →
    ((s.chip.run.input i).rawInputs[0] ↔ quietPin claim.run 1 lag i)

def receipt (s : Source bus) (n r : Nat) (j : Nat) :=
  j < n ∧ ¬returned s r (j+1)

variable {claim : Chip bus}

theorem core {b : Prop} (valid : Aperture x t b) : x (t+1) ↔ b := by
  refine ⟨?_,valid.core⟩
  exact fun on => byContradiction fun no => valid.block no _ (by omega) (by omega) on

theorem Receives.bit (go : Sends s true t n z) (rx : Receives s claim t n r)
    (lt : j < n) :
    ∃ lag, returned s r (j+1) = true ↔ quietPin claim.run 1 lag (t+12*j+6+1) := by
  obtain ⟨u,rfl,tx⟩ := go.tx
  obtain ⟨d,eq⟩ := rx.wire
  have stop := rx.closed
  rw [Nat.add_sub_cancel] at stop
  refine ⟨d,?_⟩
  rw [tx.sample (word.size _) rfl stop (Nat.succ_lt_succ lt),Alternate.inputBit]
  change (s.chip.run.input (u+12*(j+1)+3-1)).rawInputs[0] = true ↔ _
  rw [show u+12*(j+1)+3-1 = u+7+12*j+6+1 by omega,eq _ (by omega)]

theorem Receives.award (go : Sends s true t n z) (rx : Receives s claim t n r)
    (size : n ≤ m) (pulse : Emits claim.run t m (fun j => ¬w j)) :
    receipt s n r = clip n w := by
  funext j
  by_cases lt : j < n
  · obtain ⟨d,eq⟩ := rx.bit go lt
    have test := core (pulse 1 d j (by omega))
    simp [receipt,clip,lt,eq,test]
  simp [receipt,clip,lt]

end Pinwheel.Collective.Allocation
