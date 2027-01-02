import Pinwheel.Collective.HistogramOffer

/-! An individual calendar. Require service on time, with no
restriction on how many host packets carry the accepted bits. -/
namespace Pinwheel.Collective.Histogram

open Program.StreamingReady Pipeline
open Feedback.PairClock (pack)

variable {a t f i u c e q l r : Nat} {p d z : Program}
  {h : Execution a p} {k : Execution a d} {s : Execution a z}
variable {n : Nat} {σ : Skew} {x : Slot} {xs : List Slot} {v : BitVec 2} {u₁ u₂ : List Bool}
variable {right last bit : Bool} {δ j : Nat} {bs : List Bool}

structure Voter (a : Nat) where
  program : Program
  run : Execution a program
  bits : List Bool
  lag : Nat

variable {voter : Voter a}

structure Posting (v : Voter a) (right : Bool) (t n : Nat) : Prop where
  lag : v.lag ≤ 1
  ready : ∃ f, f+1 = t+v.lag ∧
    Span.Next (v.run.state f) (offer n right) v.bits.length 0 ∧
    (v.run.state f).pins = park right ∧
    ∃ l : Ledger v.run, (l.record f).consumed = [] ∧
      l.Supplied f (period n) [] v.bits

def Voter.stop (v : Voter a) (t n : Nat) := origin t n v.bits.length + v.lag - 1

structure Sent (v : Voter a) (right : Bool) (t n : Nat) : Prop where
  pulse : ∀ j (hj : j < v.bits.length) i, i < period n →
    Output (v.run.state (t+period n*j+i)).pins (v.bits[j] ∧ aperture n right v.lag i)
  cut : Comparison.Fetch (v.run.state (v.stop t n)) 1
  parked : (v.run.state (v.stop t n)).pins = park right

theorem Posting.sent (size : Scale n) (s : Posting voter right t n) :
    Sent voter right t n := by
  obtain ⟨f,atTime,boundary,idle,l,unused,feed⟩ := s.ready
  rw [← size.size right] at feed
  obtain ⟨out,_,last⟩ := Span.transmit l voter.bits [] rfl rfl boundary unused feed
  simp only [size.size] at out last
  have parked : ∀ j, j ≤ voter.bits.length →
      (voter.run.state (f+period n*j)).pins = park right := by
    intro j le
    cases j
    · simpa using idle
    rename_i j
    have pos := size.durations right
    rw [Nat.mul_succ,show f+(period n*j+period n) =
        f+period n*j+1+(period n-1) by omega]
    exact size.closed (out j le)
  have stop : voter.stop t n = f+period n*voter.bits.length := by
    unfold Voter.stop origin
    omega
  refine ⟨?_,?_,?_⟩
  · intro j hj i hi
    apply size.window (last := decide (voter.bits.length = j+1)) _ _ s.lag hi
    · rw [show t + period n*j + voter.lag = f+period n*j+1 by omega]
      exact out j hj
    intro delay
    rw [show t = f by omega]
    exact parked j (Nat.le_of_lt hj)
  · rw [stop]
    exact last
  rw [stop]
  exact parked _ (Nat.le_refl _)

def Voter.openAt (v : Voter a) (i : Nat) := clear (v.run.state i).pins

structure Finishes (v : Voter a) (t n : Nat) : Prop where
  halt : v.program.fetch 1 = some .halt
  idle : v.program.idle = {}
  done : ∀ j, v.stop t n < j → (v.run.input j).command ≠ 3

theorem Posting.rest (size : Scale n) (src : Posting voter right t n)
    (plain : Finishes voter t n) (lo : origin t n voter.bits.length ≤ i) :
    voter.openAt i = true ↔ origin t n voter.bits.length + voter.lag ≤ i := by
  have cut := src.sent size
  have lag := src.lag
  have time : voter.stop t n + 1 = origin t n voter.bits.length + voter.lag := by
    obtain ⟨f,eq,_⟩ := src.ready
    unfold Voter.stop origin
    omega
  unfold Voter.openAt
  by_cases le : voter.stop t n < i
  · obtain ⟨out,over⟩ := Comparison.halts cut.cut plain.halt
    have quiet := idleAfter (.inl over) out (fun j jl _ => plain.done j jl) le
    rw [quiet.1,plain.idle]
    exact iff_of_true (by decide) (by omega)
  rw [show i = voter.stop t n by omega,cut.parked]
  rw [(parkClosed right).2.2]
  rw [← time]
  simp

end Pinwheel.Collective.Histogram
