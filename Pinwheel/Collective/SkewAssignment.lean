import Pinwheel.Collective.SkewReplies

/-! Under independent time-varying lags, any echo can
be used by any participant. The outcome includes
failure, earliest index and a joint implementation. -/
namespace Pinwheel.Collective.Skew

open Classical Strobe Pooling
open Alternate (Tap Layer outward inward population Served Source released okAt askAt)
variable {bus n k t i j r d : Nat} {U : Type}
variable {sheets : U → Sheet n k 2} {lanes : U → Fin k → Fin 2 → Source bus}
variable {mode : Fin k → Duty} {lag : U → Lag}
variable {b : Fin k} {a : Fin 2} {u : U}
variable {outer : Tap k 2 → Chip bus} {inner : Fin k → Chip bus}
variable {seed : Fin k → Prop}

open Alternate (replies returned Closed)
variable {l : Links U k} {pop : Fin k → Nat} {delay : Fin k → U → Lag} {row : Fin n}

theorem Wiring.result [Nonempty U] (w : Wiring outer inner lanes l t n)
    (go : Codes sheets lanes mode t) (start : Start outer inner (t+5) n seed)
    (hot : ∃ b, seed b) :
    ∃ r, Options.First (Options.mergeAll (population sheets)) r ∧
      (∀ b, ∃ d, d < 2 ∧ Alternate.Edge (outer (b,none)).run (t+5+12*n+13)
        (t+5+12*n+17+10*r+d)) ∧
      ∀ b i, Alternate.Edge (outer (b,none)).run (t+5+12*n+13) i →
        stamp (t+5) n i = r ∧ (i-(t+5+12*n+17))%10 < 2 := by
  obtain ⟨r,best⟩ := Options.firstOf (Options.mergeAll (population sheets))
  have live := w.assembly go
  exact ⟨r,best,live.fall start hot best,fun _ _ obs => live.stamp start hot best obs⟩

theorem Wiring.assignment (w : Wiring outer inner lanes l t n)
    (go : Codes sheets lanes mode t) (start : Start outer inner (t+5) n seed)
    (hot : ∃ b, seed b) (station : Station lanes mode u delay pop t n)
    (obs : Alternate.Edge (outer (b,none)).run (t+5+12*n+13) i) :
    let j := stamp (t+5) n i
    Alternate.Solves sheets j (plan (replies lanes u pop) j) ∧
      ∀ fit : j < n, plan (replies lanes u pop) j =
        Options.choose (population sheets) ⟨j,fit⟩ := by
  letI : Nonempty U := ⟨u⟩
  obtain ⟨r,best,_,each⟩ := w.result go start hot
  dsimp only
  rw [(each b i obs).1]
  exact ⟨station.valid go best,fun fit => funext (station.pick go ⟨r,fit⟩)⟩

end Pinwheel.Collective.Skew
