import Pinwheel.Collective.MirrorBack

/-! A single counter on the last supply stream measures the
number of unpaid units. It starts listening at the first dummy slot. -/
namespace Pinwheel.Collective.Mirror

open Classical Program.StreamingReady Pipeline Skew Ordinal Allocation
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Allocation.Stream}
variable {v : Fin 3} {lag : Lag} {x y : Line}
variable {b : Bid} {u₁ : Hall.Job} {bit full : Bool}
variable {src back : Taps}
variable {row : Row bus}
variable {xs : List (Row bus)} {lossChip : Chip bus} {ts : List Nat}

def Monitor (h : Execution bus p) (src : Taps) (t m n : Nat) :=
  ∃ lag, Attached copy h (src lag) (t+12*n) (m-n) 0

def shift (n : Nat) (z : Allocation.Stream) (i : Nat) := z (n+i)

theorem late (data : Carries x t m z) :
    Carries x (t+12*n) (m-n) (shift n z) := by
  intro i lt
  rw [show t+12*n+12*i = t+12*(n+i) by omega]
  exact data _ (by omega)

theorem Monitor.measure (monitor : Monitor h src t m n)
    (data : Transport src t m z) (tail : Tail n d z) (spare : n+d < m) :
    Alarm h (t+12*n) d := by
  obtain ⟨lag,link⟩ := monitor
  have run := (link.positive rfl).run (late (n := n) (data lag))
  apply run.time
  refine ⟨by omega,first ((tail _ (by omega)).mpr (by omega)) ?_⟩
  intro i lt on
  have := (tail (n+i) (by omega)).mp on
  omega

end Pinwheel.Collective.Mirror
