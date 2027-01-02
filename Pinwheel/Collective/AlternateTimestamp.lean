import Pinwheel.Collective.AlternatePrefix

/-! Restrict the observer to a busy pin and a clock.
Watch only the clearing interval. -/
namespace Pinwheel.Collective.Alternate

open Classical Pooling Strobe
open Feedback.Drain (Fell)

variable {bus n k m j i t d : Nat} {U : Type}
variable {sheets : U → Sheet n k m} {lanes : U → Fin k → Fin m → Source bus}
variable {b : Fin k} {a zero : Fin m}
variable {outer : Tap k m → Chip bus} {inner : Fin k → Chip bus}
variable {pin : Tap k m → Fin 3} {seed : Fin k → Prop} {r : Nat}
variable {c z : Nat → Prop} {group : Fin k → Nat → Prop}

open Feedback.PairClock (pack)

variable {s : Source bus} {q : Nat}

open Program.StreamingReady Pipeline

structure Edge {p : Program} (h : Execution bus p) (start i : Nat) : Prop where
  after : start ≤ i
  high : ∀ j, start ≤ j → j ≤ i → (h.state j).phase.busy
  low : (h.state (i+1)).phase.busy = false

def stamp (t n i : Nat) := (i-(t+8*n+15))/4

theorem Edge.unique {p : Program} {h : Execution bus p}
    (x : Edge h t i) (y : Edge h t j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have on := y.high (i+1) (Nat.le_succ_of_le x.after) lt
    simp [x.low] at on
  · exact eq
  have on := x.high (j+1) (Nat.le_succ_of_le y.after) gt
  simp [y.low] at on

theorem Wiring.fall [Nonempty U] (go : Wiring outer inner pin c z group lanes zero t n)
    (offers : Codes sheets lanes zero t)
    (begin : Launch outer inner (t+2) n seed) (hot : ∃ b, seed b)
    (best : Options.First (Options.mergeAll (population sheets)) r) (b : Fin k) :
    Edge (outer (b,none)).run (t+8*n+11) (t+8*n+15+4*r) := by
  have doneAt := (go.report offers begin hot best).2 b
  refine ⟨by omega,?_,by simp [doneAt.2,Phase.busy]⟩
  intro j lo hi
  exact doneAt.priorBusy (fun i le _ => (go.stopA _).quiet i (by omega)) hi

theorem Wiring.stamp [Nonempty U] (go : Wiring outer inner pin c z group lanes zero t n)
    (offers : Codes sheets lanes zero t)
    (begin : Launch outer inner (t+2) n seed) (hot : ∃ b, seed b)
    (best : Options.First (Options.mergeAll (population sheets)) r)
    (obs : Edge (outer (b,none)).run (t+8*n+11) i) :
    Alternate.stamp t n i = r := by
  rw [obs.unique (go.fall offers begin hot best b),Alternate.stamp]
  omega

end Pinwheel.Collective.Alternate
