import Pinwheel.Collective.SkewBoot

/-! One timed event selects the row even when every
edge in the computation may have a different lag. -/
namespace Pinwheel.Collective.Skew

open Classical Strobe Pooling
open Alternate (Layer balance spent after Path Tap latched outward inward pulse state)
variable {bus n k m t i j r d : Nat} {p : Sheet n k m → Prop} {first : Fin n → Fin k → Fin m}
variable {outer : Tap k m → Chip bus} {inner : Fin k → Chip bus}
variable {pinA : Tap k m → Fin 3} {pinB : Fin k → Fin 3}
variable {outLag : Tap k m → Fin k → Lag} {inLag : Fin k → Tap k m → Lag}
variable {outLine : Tap k m → Line} {inLine : Fin k → Line} {seed : Fin k → Prop} {b : Fin k}

structure Assembly (outer : Tap k m → Chip bus) (inner : Fin k → Chip bus)
    (first : Fin n → Fin k → Fin m) (p : Sheet n k m → Prop)
    (pinA : Tap k m → Fin 3) (pinB : Fin k → Fin 3)
    (outLag : Tap k m → Fin k → Lag) (inLag : Fin k → Tap k m → Lag)
    (outLine : Tap k m → Line) (inLine : Fin k → Line) (t : Nat) : Prop where
  up : Harness outer inner (outward first p) pinB outLag outLine 7 t (n+1) (t+12*n+13) n
  down : Harness inner outer (inward first p) pinA inLag inLine 13 (t+6) n (t+12*n+13) n

def stamp (t n i : Nat) := (i-(t+12*n+17))/10

theorem Assembly.endAt (w : Assembly outer inner first p pinA pinB outLag inLag outLine inLine t)
    (start : Start outer inner t n seed) (hot : ∃ b, seed b) (best : Options.First (Options.mergeAll p) r) (b : Fin k) :
    Ended (outer (b,none)).run (t+12*n+13+10*r) := by
  obtain ⟨a,z⟩ := start.run w.up w.down
  have path := Alternate.route (first := first) (p := p) hot
  have doneAt := (a.go path z).out (b,none)
  have paid := Alternate.echo.paid (first := first) hot best b
  rw [balance,show n-spent (pulse first p seed) (n+1) (b,none) = r by omega] at doneAt
  exact doneAt

theorem Assembly.fall (w : Assembly outer inner first p pinA pinB outLag inLag outLine inLine t)
    (start : Start outer inner t n seed) (hot : ∃ b, seed b) (best : Options.First (Options.mergeAll p) r) (b : Fin k) :
    ∃ d, d < 2 ∧ Alternate.Edge (outer (b,none)).run (t+12*n+13) (t+12*n+17+10*r+d) := by
  obtain ⟨d,small,edge,_⟩ := w.endAt start hot best b
  rw [show t+12*n+13+10*r+4 = t+12*n+17+10*r by omega] at edge
  refine ⟨d,small,by omega,?_,by simp [edge.2,Program.StreamingReady.Phase.busy]⟩
  intro j lo hi
  exact edge.priorBusy (fun i le _ => (w.up.final _).quiet i (by omega)) hi

theorem Assembly.stamp (w : Assembly outer inner first p pinA pinB outLag inLag outLine inLine t)
    (start : Start outer inner t n seed) (hot : ∃ b, seed b) (best : Options.First (Options.mergeAll p) r)
    (obs : Alternate.Edge (outer (b,none)).run (t+12*n+13) i) :
    Skew.stamp t n i = r ∧ (i-(t+12*n+17))%10 < 2 := by
  obtain ⟨d,small,edge⟩ := w.fall start hot best b
  rw [obs.unique edge,Skew.stamp]
  omega

end Pinwheel.Collective.Skew
