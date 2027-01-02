import Pinwheel.Collective.DeadlineLine
import Pinwheel.Collective.DeadlinePolicy

/-! From the pooled ready dates and policy contract to a triggered capture and host ledger. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}
open Program.StreamingReady Pipeline Cycle Cadence SampleLine
open Strobe (Chip)
variable {I : Type} {a f δ : Nat} {p : Program} {h : Execution a p}
  {party : I → Chip a} {lags : I → Nat} {locals : I → List Bool}
  {low high : Fin 256}
open Skew
open Allocation (quietPin)
variable {ys : Nat → Nat}
variable {c : Nat → Chip a} {tap : Nat → Lag}
variable {measures : Nat → Meter} {data : Line} {V : Nat → Nat → Prop}

structure Bank (party : I → Chip a) (c : Nat → Chip a) (measures : Nat → Meter)
    (A m : Nat) (b : Nat → Nat) (Q n f t : Nat) : Prop where
  setup : ∀ i, i ≤ m → Config A b Q n i (measures i)
  wire : ∀ i, i ≤ m → Tally.Line party (c i).run f
  start : ∀ i, i ≤ m → Reader (measures i).listener (c i).run f
    (measures i).credits (measures i).extra
  lead : ∀ i, i ≤ m → f+(measures i).listener.gap ≤ t
  stay : ∀ i, i ≤ m → Stable (c i).run (t+2) (epoch t A m n Q+1)

def times (measures : Nat → Meter) (t A m : Nat) (gs : List Nat) (δ i : Nat) :=
  Spectrum.stop t (width A m) (A+i) (measures i).credits gs δ (measures i).low + (measures i).extra

theorem Bank.clocks (cfg : Bank party c measures A m b Q gs.length f t)
    (input : Input A m gs)
    (bank : Ballot party locals lags f t (Spectrum.encode (width A m) gs))
    (first : Cadence.Earliest lags δ) :
    Stream c (times measures t A m gs δ) t m (epoch t A m gs.length Q+1) := by
  intro i bound
  have setup := cfg.setup i bound
  refine ⟨setup.early input,?_,cfg.stay i bound⟩
  have pos : 0 < A+i := by have := input.1; omega
  exact Spectrum.alarmTail bank first (cfg.wire i bound) (cfg.start i bound) (cfg.lead i bound) pos
    setup.rate (input.wide bound) input.2.1 (setup.spare input)

theorem consult (cfg : Bank party c measures A m b Q gs.length f t)
    (input : Input A m gs) (order : Gaps A m b g) (ref : b 0 = 0)
    (bank : Ballot party locals lags f t (Spectrum.encode (width A m) gs))
    (first : Cadence.Earliest lags δ) (skew : δ ≤ 1) (margin : δ+2 ≤ g)
    (policy : Table A m b g (epoch t A m gs.length Q) V data)
    (rx : Address.RequestAt false h (t+1))
    (link : Team.Linked h data (line c tap m) (t+1+2)) :
    ∃ i, Wins A m b gs i ∧ Minimum A m gs (lack A gs i) ∧
      (Labeled A m b g → 0 < lack A gs i → Last (lack A gs) m i) ∧
      ∃ y, y + signal A b gs i = epoch t A m gs.length Q + δ ∧
        Sample h (t+1) y (V (lack A gs i) (label (lack A gs i) i)) := by
  let ys := times measures t A m gs δ
  have stamps : ∀ i, i ≤ m → Stamp A b gs (epoch t A m gs.length Q+δ) i (ys i) :=
    fun i hi => (cfg.setup i hi).stamp input
  obtain ⟨i,top,best,price⟩ := race input ref stamps
  have clocks := cfg.clocks input bank first
  have seen := strike (ys := ys) clocks top (by omega) tap
  have readyRx : t+1+2 ≤ ys i+1 := by have early : t+2 ≤ ys i := (clocks i top.1).1; omega
  refine ⟨i,best,best.minimum order,best.latest order,ys i,price,receive rx link readyRx seen ?_⟩
  intro u lo hi
  apply policy i top.1 (lack A gs i) (Nat.sub_le _ _) u
  unfold Slot
  unfold signal at price
  omega

end Pinwheel.Collective.Deadline
