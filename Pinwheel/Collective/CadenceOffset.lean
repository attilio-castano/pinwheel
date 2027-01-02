import Pinwheel.Collective.CadenceTogether
import Pinwheel.Collective.CadenceRepair

/-! Move the terminal marker into the middle of a four-clock decision gap. -/
namespace Pinwheel.Collective.Cadence

open Program.StreamingReady Pipeline Cycle Feedback
open Feedback.Drain (Fell Idle)
open Histogram (marker Silent)
open Stages

variable {a f t i j k m n q δ : Nat} {p : Program} {h : Execution a p}
variable {d : Profile} {u v w : List Bool}
open Tally SampleLine
open Strobe (Chip)

variable {I : Type} {party : I → Chip a} {lags : I → Nat}
variable {locals : I → List Bool} {low high : Fin 256}

def stamp (t n : Nat) (w : List Bool) (δ : Nat) := t+4*n+4*w.count false+δ

/-- n credits on the fast reader. m credits on the guard checking allowance b. -/
structure Bias (d : Profile) (k n m b : Nat) : Prop where
  rate : d.stride = 4*k
  offset : 4*(k*m) = 4*n+4*b+2+d.lo.val

variable {b D : Nat}

theorem Bias.ofCycles (lo : low.val+2 = 4*D) (hi : high.val+2 = 4*(k-D))
    (count : k*m = n+b+D) : Bias (hear low high) k n m b := by
  constructor
  · unfold Profile.stride hear
    simp only
    omega
  unfold hear
  simp only
  omega

theorem Bias.timing (bias : Bias d k n m b) (t δ : Nat) (w : List Bool) :
    date d t k m w δ = t+4*n+4*(served k 0 w+b)+δ+2 := by
  have := bias.offset
  unfold date
  omega

theorem Bias.separation (bias : Bias d k n m b) (pos : 0 < k) (t δ : Nat) (w : List Bool) :
    (loss k w ≤ b → stamp t n w δ + 2 ≤ date d t k m w δ) ∧
    (b < loss k w → date d t k m w δ + 2 ≤ stamp t n w δ) := by
  rw [bias.timing]
  have := used pos w
  unfold loss stamp
  omega

theorem reference (bank : Ballot party locals lags f t w) (first : Earliest lags δ)
    (wire : Line party h f) (cfg : Meter.Start (hear 0 0) h f n)
    (pad : Padded 1 w) (size : w.length ≤ n) :
    Edge h (t+2) (stamp t n w δ) := by
  have go := synchronized bank first wire cfg
    (show f+2 ≤ t by have := bank.lead; omega) (by decide) rfl pad (by simpa using size)
  rw [date,single,Nat.one_mul] at go
  exact go

theorem check (bank : Ballot party locals lags f t w) (first : Earliest lags δ)
    (wire : Line party h f) (cfg : Meter.Start (hear low high) h f m)
    (lead : f+(hear low high).gap ≤ t) (pos : 0 < k)
    (bias : Bias (hear low high) k n m b) (pad : Padded k w) (size : w.length ≤ n) :
    ∃ y, Edge h (t+2) y ∧ (loss k w ≤ b → stamp t n w δ + 2 ≤ y) ∧
      (b < loss k w → y + 2 ≤ stamp t n w δ) := by
  have := bias.offset
  exact ⟨_,synchronized bank first wire cfg lead pos bias.rate pad (by omega),bias.separation pos t δ w⟩

end Pinwheel.Collective.Cadence
