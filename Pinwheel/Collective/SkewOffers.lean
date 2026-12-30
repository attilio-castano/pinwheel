import Pinwheel.Collective.SkewMasks

/-! Align each owner's two TX speeds with independent delays in both directions. -/
namespace Pinwheel.Collective.Skew

open Classical Strobe Pooling
open Alternate (Tap Layer outward inward population Served Source released okAt askAt)
variable {bus n k t i j r d : Nat} {U : Type}
variable {sheets : U → Sheet n k 2} {lanes : U → Fin k → Fin 2 → Source bus}
variable {mode : Fin k → Duty} {lag : U → Lag}
variable {b : Fin k} {a : Fin 2} {u : U}

structure Codes (sheets : U → Sheet n k 2) (lanes : U → Fin k → Fin 2 → Source bus)
    (mode : Fin k → Duty) (t : Nat) : Prop where
  quick : ∀ u b, Served (lanes u b 0) fast (t+3) (2*(n+1))
  slow : ∀ u b, Streams (lanes u b 1) (mode b) t n
  grant : ∀ u b j, j ≤ n → ((lanes u b 0).data (2*j) ↔ okAt (sheets u) b 0 j)
  other : ∀ u b j, j ≤ n → ((lanes u b 1).data j ↔ okAt (sheets u) b 1 j)
  ask : ∀ u b j, j ≤ n → ((lanes u b 0).data (2*j+1) ↔ askAt (sheets u) b j)

def net (lanes : U → Fin k → Fin 2 → Source bus) (lag : U → Lag)
    (b : Fin k) (a : Fin 2) : Line :=
  fun i => ∀ u, (lag u).sees (released (lanes u b a) 0) i

theorem fast.held {s : Source bus} {lag : Lag} (run : Served s fast t n)
    (lt : j < n) (lo : t+6*j+2 ≤ i) (hi : i ≤ t+6*j+5) :
    lag.sees (released s 0) i ↔ s.data j := by
  have := lag.now i
  have := lag.prior i
  rw [Lag.sees,show lag.tick i = t+6*j+(lag.tick i-(t+6*j)) by omega]
  exact data run lt (by omega) (by omega)

theorem Streams.held {s : Source bus} {mode : Duty} {lag : Lag} (run : Streams s mode t n)
    (le : j ≤ n) (lo : t+mode.start+12*j+2 ≤ i) (hi : i ≤ t+mode.start+12*j+11) :
    lag.sees (released s 0) i ↔ s.data j := by
  have := lag.now i
  have := lag.prior i
  let d := lag.tick i-(t+mode.start+12*j)
  have bound : 0 < d ∧ d < 12 := by unfold d; omega
  rw [Lag.sees,show lag.tick i = t+mode.start+12*j+d by unfold d; omega,
    (run.wave le bound.1 (by omega)).1,or_iff_left (by omega)]

theorem Codes.granted (go : Codes sheets lanes mode t) (le : j ≤ n)
    (lo : t+5+12*j ≤ i) (hi : i < t+5+12*j+3) :
    net lanes lag b a i ↔ ∀ u, okAt (sheets u) b a j := by
  unfold net
  apply forall_congr'
  intro u
  have bit : a = 0 ∨ a = 1 := by omega
  rcases bit with rfl|rfl
  · exact (fast.held (go.quick u b) (j := 2*j) (by omega) (by omega) (by omega)).trans
      (go.grant u b j le)
  have := (mode b).bounds
  exact ((go.slow u b).held le (by omega) (by omega)).trans (go.other u b j le)

theorem Codes.asked (go : Codes sheets lanes mode t) (lt : j < n)
    (lo : t+11+12*j ≤ i) (hi : i < t+11+12*j+3) :
    net lanes lag b 0 i ↔ ∀ u, askAt (sheets u) b j := by
  unfold net
  apply forall_congr'
  intro u
  exact (fast.held (go.quick u b) (j := 2*j+1) (by omega) (by omega) (by omega)).trans
    (go.ask u b j (Nat.le_of_lt lt))

theorem Codes.done (go : Codes sheets lanes mode t) (gt : t+12*n+16 < i) :
    net lanes lag b a i := by
  intro u
  have := (lag u).prior i
  have bit : a = 0 ∨ a = 1 := by omega
  rcases bit with rfl|rfl
  · apply (go.quick u b).after (i := (lag u).tick i) _ 0
    rw [show Pipeline.Span.size fast = 6 by rfl]
    omega
  exact (go.slow u b).after (i := (lag u).tick i) (by omega) 0

end Pinwheel.Collective.Skew
