import Pinwheel.Collective.PairsBudget

/-! Exact frontier in the absence of additional state, allowing
arbitrary reconfiguration of a fixed set of incidences each round. -/
namespace Pinwheel.Collective.Pairs

open Concept Crossing Classical

variable {G : Type} {d h j : Nat}
variable {r : Nat → Context (Node d) G} {w t : Nat}
def Feasible (d h w t : Nat) :=
  ∃ (G : Type) (r : Nat → Context (Node d) G), Solves r h ∧ Wired r h w t

theorem feasible (pos : 0 < h) (d : Nat) : Feasible d h (width d h) (taps d h) := by
  obtain ⟨p,fit,price⟩ := budget pos d
  have wires := estimated p (peak d h)
  rw [price] at wires
  exact ⟨_,board (peak d h) p,board.solves fit,wires⟩

theorem law (pos : 0 < h) : Feasible d h w t ↔ width d h ≤ w ∧ taps d h ≤ t := by
  constructor
  · rintro ⟨_,_,ok,fit⟩; exact lower pos ok fit
  rintro ⟨columns,incidences⟩
  obtain ⟨G,r,ok,⟨ls,a,b⟩,⟨us,c,e⟩⟩ := feasible pos d
  exact ⟨G,r,ok,⟨ls,by omega,b⟩,⟨us,by omega,e⟩⟩

theorem examples :
    ([1,2,3,4,5,6,8,12,25].map (fun h => (width 12 h,taps 12 h))) =
      [(4120,53272),(88,856),(40,232),(32,128),(32,104),(28,76),(28,68),(26,50),(26,50)] := by
  decide +kernel

end Pinwheel.Collective.Pairs
