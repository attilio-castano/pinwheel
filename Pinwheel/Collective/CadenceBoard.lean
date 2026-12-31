import Pinwheel.Collective.CadenceReceiver

/-! Independent time comparisons serve as one conjunctive RX guard. -/
namespace Pinwheel.Collective.Cadence

open Classical Program.StreamingReady Pipeline Skew
open Allocation (quietPin)
open Address (CaptureAt RequestAt ReadBack)
open Strobe (Chip)

variable {a f t i j x y k m n q δ b : Nat} {p : Program} {h : Execution a p}
variable {p' : Program} {out : Execution a p'} {lag : Lag} {data clock : Line}
variable {goal : Prop}
open SampleLine

structure Test (a : Nat) where
  chip : Chip a
  period : Nat
  allowance : Nat
  credits : Nat
  low : Fin 256
  high : Fin 256
  lag : Lag

variable {I J : Type} {party : I → Chip a} {lags : I → Nat} {locals : I → List Bool}
variable {w : List Bool} {rule : Test a} {tests : J → Test a}

def Test.output (r : Test a) := quietPin r.chip.run 1 r.lag
def Test.passes (r : Test a) (w : List Bool) := loss r.period w ≤ r.allowance

def deadline (t n : Nat) (w : List Bool) := t+4*n+4*w.length+1

structure Connected (party : I → Chip a) (f t n : Nat) (w : List Bool) (r : Test a) : Prop where
  wire : Tally.Line party r.chip.run f
  cfg : Meter.Start (hear r.low r.high) r.chip.run f r.credits
  lead : f+(hear r.low r.high).gap ≤ t
  bias : Bias (hear r.low r.high) r.period n r.credits r.allowance
  pos : 0 < r.period
  pad : Padded r.period w
  stays : Stable r.chip.run (t+2) (deadline t n w)

def bundle (tests : J → Test a) : Line := fun i => ∀ j, (tests j).output i

theorem inTime (small : δ ≤ 1) (t n : Nat) (w : List Bool) :
    stamp t n w δ ≤ deadline t n w := by
  have h : w.count false ≤ w.length := List.count_le_length
  unfold stamp deadline
  omega

theorem Stable.short (s : Stable h f x) (le : y ≤ x) : Stable h f y := by
  exact ⟨s.1,fun j lo hi => s.2 j lo (by omega)⟩

theorem Connected.aligned (q : Connected party f t n w rule)
    (bank : Ballot party locals lags f t w) (first : Earliest lags δ)
    (small : δ ≤ 1) (load : 0 < n) (size : w.length ≤ n)
    (lo : stamp t n w δ+1 ≤ i) (hi : i ≤ stamp t n w δ+2) :
    rule.output i ↔ rule.passes w := by
  have off := q.bias.offset
  have edge := synchronized bank first q.wire q.cfg q.lead q.pos q.bias.rate q.pad (by omega)
  have lim := q.bias.separation q.pos t δ w
  apply judge edge (q.stays.short (inTime small t n w)) _ lim.1
    (fun bad => lim.2 (Nat.lt_of_not_ge bad)) rule.lag _ lo hi
  · rw [q.bias.timing]
    omega
  unfold stamp
  omega

theorem decideAll (bank : Ballot party locals lags f t w) (load : 0 < n)
    (size : w.length ≤ n) (pad : Padded 1 w)
    (wire : Tally.Line party h f) (cfg : Meter.Start (hear 0 0) h f n)
    (stay : Stable h (t+2) (deadline t n w))
    (links : ∀ j, Connected party f t n w (tests j))
    (rx : RequestAt false out (t+1))
    (link : Team.Linked out (bundle tests) (quietPin h 1 lag) (t+1+2)) :
    ∃ δ, δ ≤ 1 ∧ Earliest lags δ ∧
      Sample out (t+1) (stamp t n w δ) (∀ j, (tests j).passes w) := by
  obtain ⟨δ,small,first⟩ := initial bank
  have pin := reference bank first wire cfg pad size
  have time : t+1+2 ≤ stamp t n w δ+1 := by unfold stamp; omega
  have shot := arrow pin (stay.short (inTime small t n w)) lag (by omega : t+2+1 ≤ t+1+2) time
  refine ⟨δ,small,first,receive rx link time shot ?_⟩
  intro i lo hi
  exact forall_congr' (fun j => (links j).aligned bank first small load size lo hi)

end Pinwheel.Collective.Cadence
