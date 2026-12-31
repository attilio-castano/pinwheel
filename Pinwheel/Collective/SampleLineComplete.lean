import Pinwheel.Collective.SampleLineBank
import Pinwheel.Collective.MeterSaturate

/-! One credit per stride suffices, even in the case of a full trace. -/
namespace Pinwheel.Collective.SampleLine

open Tally Program.StreamingReady Pipeline
open Strobe (Chip)
open Cycle (hits act Profile)
open Feedback.Drain (Fell)

variable {a f t n i j k m δ : Nat} {p : Program} {h : Execution a p}
variable {u w : List Bool} {I : Type} {party : I → Chip a} {lags : I → Nat}
variable {locals : I → List Bool} {r : Fin 256}

theorem room (pos : 0 < k) (duration : w.length ≤ k*n) :
    hits k 0 w ≤ n := by
  have cap := Cycle.accounting pos w
  have small := Cycle.closed w pos
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := k)
  rw [Nat.mul_succ,Nat.mul_comm k (hits k 0 w)]
  omega

theorem Ballot.complete (q : Ballot party locals lags f t w)
    (link : Line party h f) (cfg : Meter.Start (guard r) h f n) (rate : (guard r).stride = 4*k)
    (pos : 0 < k) (load : 0 < n) (duration : w.length ≤ k*n) :
    ∃ δ, δ ≤ 1 ∧ Fell h (Meter.date t 4 k n w+δ) ∧
      Meter.report t 4 k n w.length (Meter.date t 4 k n w+δ) = (hits k 0 w,act k w 0) := by
  have := q.lead
  have space := room pos duration
  obtain ⟨δ,cap,done⟩ := cfg.complete (by omega) rfl rate pos load space duration
    (fun _ => q.before link) (q.during link) (fun _ => q.after link)
  exact ⟨δ,cap,done,Meter.read pos space (by omega)⟩

end Pinwheel.Collective.SampleLine
