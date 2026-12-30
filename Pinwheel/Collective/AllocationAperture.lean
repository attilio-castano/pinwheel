import Pinwheel.Collective.AllocationPulse

/-! The forwarding phase may see the last veto at its first tick.
It cannot see it at the guaranteed sample one tick later. -/
namespace Pinwheel.Collective.Allocation

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Stream}
variable {v : Fin 3} {lag : Lag}

def quietPin (h : Execution bus p) (v : Fin 3) (lag : Lag) : Line :=
  fun i => ¬lag.sees (output h v) i

def Emits (h : Execution bus p) (t m : Nat) (z : Stream) :=
  ∀ v lag j, j < m → Aperture (quietPin h v lag) (t+12*j+6) (z j)

variable {b : Prop}

theorem Present.read (happens : Present g h t b)
    (lo : t+6 ≤ i) (hi : i < t+6+3) :
    quietPin h v lag i ↔ ¬((if b then g.pulse else g.rest).enabled[v.val] = true) := by
  have := lag.prior i
  have := lag.now i
  rw [quietPin,Lag.sees,output,happens (lag.tick i) (by omega) (by omega)]

theorem Present.copying (happens : Present copy h t b) :
    Aperture (quietPin h v lag) (t+6) b := by
  have eq : ∀ i, t+6 ≤ i → i < t+6+3 → (quietPin h v lag i ↔ b) := by
    intro i lo hi
    rw [happens.read lo hi]
    have on : ∀ v : Fin 3, copy.rest.enabled[v.val]'v.isLt = true := by decide +kernel
    have off : ∀ v : Fin 3, copy.pulse.enabled[v.val]'v.isLt = false := by decide +kernel
    split <;> simp_all
  exact ⟨(eq _ (by omega) (by omega)).mpr,fun no i lo hi => mt (eq i lo hi).mp no⟩

theorem Present.vetoing (happens : Present veto h t b) :
    Aperture (quietPin h v lag) (t+6) (¬b) := by
  have eq : ∀ i, t+6 ≤ i → i < t+6+3 → (quietPin h v lag i ↔ ¬b) := by
    intro i lo hi
    rw [happens.read lo hi]
    have on : ∀ v : Fin 3, veto.pulse.enabled[v.val]'v.isLt = true := by decide +kernel
    have off : ∀ v : Fin 3, veto.rest.enabled[v.val]'v.isLt = false := by decide +kernel
    split <;> simp_all
  exact ⟨(eq _ (by omega) (by omega)).mpr,fun no i lo hi => mt (eq i lo hi).mp no⟩

theorem Terminal.free (last : Terminal g h t d) (after : t ≤ i) (yes : b) :
    Aperture (quietPin h v lag) (i+6) b := by
  refine ⟨fun _ => ?_,fun no => False.elim (no yes)⟩
  have := lag.prior (i+6+1)
  have := last.lag
  simp [quietPin,Lag.sees,output,last.rest (lag.tick (i+6+1)) (by omega)]

end Pinwheel.Collective.Allocation
