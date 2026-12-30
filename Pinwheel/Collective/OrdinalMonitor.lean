import Pinwheel.Collective.OrdinalArray

/-! One listener may substitute any stream of permissions for its
second strobe provided it also permits the clear pulses. -/
namespace Pinwheel.Collective.Ordinal

open Classical Skew Strobe Pooling
open Alternate (Layer Path outward inward population Source)
variable {bus n k i j t q : Nat} {U : Type}
variable {p : Sheet n k 2 → Prop} {seed : Fin k → Prop} {enable : Nat → Prop}
open Feedback.PairClock (pack)
variable {outer : Port k → Chip bus} {inner : Fin k → Chip bus}
variable {sheets : U → Sheet n k 2} {lanes : U → Fin k → Fin 2 → Source bus}
variable {mode : Fin k → Duty}
variable {l : Layout U k} {obs : Chip bus}
variable {x y : Line} {pin : Fin k → Fin 3} {lag : Fin k → Lag}

def monitor (inner : Fin k → Chip bus) (pin : Fin k → Fin 3) (lag : Fin k → Lag)
    (x : Line) (i : Nat) :=
  x i ∧ ¬∃ b, taps inner pin (fun _ => lag) () i b

structure Probe (obs : Chip bus) (inner : Fin k → Chip bus) (pin : Fin k → Fin 3)
    (lag : Fin k → Lag) (x y : Line) (t n q : Nat) : Prop where
  start : ∃ f r, Launch veto obs.run f r ∧ f+12 = t+5 ∧ r+1 = q
  clock : Early bus t n x
  inputs : ∀ i, t ≤ i+2 → (obs.run.input i).rawInputs =
    pack (decide (monitor inner pin lag x i)) (decide (y i))
  stop : Alignment.Final obs.run (t+5+12)

structure Filter (y : Line) (enable : Nat → Prop) (t n : Nat) : Prop where
  answers : ∀ j, j < n+1 → Aperture y (t+5+12*j) (enable j)
  openAt : ∀ j, j ≤ n → y (t+12*n+18+10*j+1)

theorem unrestricted (clock : Early bus t n y) : Filter y (fun _ => True) t n := by
  exact ⟨clock.clock.cell,clock.clock.clear⟩

theorem Probe.watch (probe : Probe obs inner pin lag x y t n q)
    (window : Filter y enable t n) :
    Watch obs inner enable pin lag (both x y) (t+5) n q := by
  refine ⟨probe.start,?_,probe.stop⟩
  rw [show t+5+12*n+13 = t+12*n+18 by omega]
  refine ⟨by omega,fun _ => probe.clock.clock.gate window.answers window.openAt,?_,?_⟩
  · intro a i lo
    rw [packed (probe.inputs i (by omega))]
    simp [monitor,Alternate.free,detect,both,and_comm,and_assoc,and_left_comm]
  intro _
  exact ⟨probe.stop.last,probe.stop.openPin,fun i lo => probe.stop.quiet i (by omega)⟩

theorem Probe.read [Nonempty U] (probe : Probe obs inner pin lag x y t n q)
    (window : Filter y enable t n) (board : ArrayRun outer inner lanes l t n)
    (go : Codes sheets lanes mode t) (start : Start outer inner (t+5) n seed)
    (hot : ∃ b, seed b) :
    Listener obs.run (t+5+12) n q (qualifies (population sheets) enable) := by
  have result := (probe.watch window).read (board.run go start) hot
  rwa [stream] at result

theorem Probe.positive (probe : Probe obs inner pin lag x y t n q) : 0 < q := by
  obtain ⟨_,r,_,_,eq⟩ := probe.start
  omega

theorem Probe.observe [Nonempty U] (probe : Probe obs inner pin lag x y t n q)
    (window : Filter y enable t n) (board : ArrayRun outer inner lanes l t n)
    (go : Codes sheets lanes mode t) (start : Start outer inner (t+5) n seed)
    (hot : ∃ b, seed b) (fit : q ≤ n+1) :
    ∃ i, Observed obs.run (t+5+12) n q (qualifies (population sheets) enable) i := by
  exact (probe.read window board go start hot).observe probe.positive fit

end Pinwheel.Collective.Ordinal
