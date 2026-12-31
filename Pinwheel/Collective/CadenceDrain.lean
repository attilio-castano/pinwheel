import Pinwheel.Collective.CadenceMarker
import Pinwheel.Collective.StagesClock

/-! Raw reading plus an exact tail alignment gives a one-shot completion signal. -/
namespace Pinwheel.Collective.Cadence

open Program.StreamingReady Pipeline Cycle Feedback
open Feedback.Drain (Fell Idle)
open Histogram (marker Silent)
open Stages

variable {a f t i j k m n q δ : Nat} {p : Program} {h : Execution a p}
variable {d : Profile} {u v w : List Bool}

def date (d : Profile) (t k n : Nat) (w : List Bool) (δ : Nat) :=
  t+4*(k*n)+4*served k 0 w+δ-d.lo.val

/-- Separate entry into the waiting stream from the cost of exiting it. -/
structure Reader (d : Profile) (h : Execution a p) (f n q : Nat) : Prop where
  row : p.fetch 0 = some d.instruction
  cmd : (h.input f).command = 3
  allow : (h.state f).canStart (h.input f)
  count : (h.input f).startCount.toNat = n
  tail : Tail h q

theorem Reader.simple (cfg : Meter.Start d h f n) : Reader d h f n 0 :=
  ⟨cfg.row,cfg.cmd,cfg.allow,cfg.count,haltTail cfg.halt⟩

theorem settle (now : d.Live h t 0 (n+1))
    (quiet : ∀ i, t ≤ i → i < t+δ → d.matchAt h i = false)
    (all : ∀ i, t+δ ≤ i → d.matchAt h i) (row : Tail h q) :
    Edge h (t+2) (t+δ+d.stride*(n+1)-d.lo.val + q) := by
  have next := now.wait (by omega) (Nat.le_add_right _ δ) quiet
  have done := dense next row all
  rw [Profile.wake,Profile.gap] at done
  rw [Nat.mul_succ,show t+δ+(d.stride*n+d.stride)-d.lo.val =
      t+δ+d.stride*n+d.stride+2-(d.lo.val+2) by omega]
  refine ⟨done.stop,Silent.join ?_ done.before,done.rest⟩
  intro i lo hi
  have atI := now.wait (t := i-2) (by omega) (by omega) (fun j a b => quiet j a (by omega))
  rw [marker,show i = i-2+2 by omega,atI.1.2.2.2.2.2]
  split <;> simp [held]

theorem measured (cfg : Reader d h f n q) (lo : f+d.gap ≤ t)
    (pos : 0 < k) (rate : d.stride = 4*k) (spare : hits k 0 w < n)
    (before : ∀ i, f+d.gap ≤ i → i < t → d.matchAt h i = false)
    (zero : act k w 0 = 0) (trace : Meter.Reads d h t u) (size : u.length = 4*w.length)
    (bill : hits d.stride 0 u = hits k 0 w) (clear : act d.stride u 0 = 0)
    (quiet : ∀ i, t+4*w.length ≤ i → i < t+4*w.length+δ → d.matchAt h i = false)
    (all : ∀ i, t+4*w.length+δ ≤ i → d.matchAt h i) :
    Edge h (t+2) (date d t k n w δ + q) := by
  have live := (Profile.start cfg.row cfg.cmd cfg.allow cfg.count (by omega)).wait (by omega) lo before
  let r := n-hits k 0 w-1
  have eq : n = hits d.stride 0 u + (r+1) := by unfold r; omega
  rw [eq] at live
  obtain ⟨now,off⟩ := Meter.consume (by omega : 0 < r+1) trace live
  rw [size,clear] at now
  rw [size] at off
  have done := settle now quiet all cfg.tail
  rw [rate,Nat.mul_assoc] at done
  have eq' := balance pos w
  rw [zero] at eq'
  have le := Nat.mul_le_mul_left k (Nat.le_of_lt spare)
  rw [show r+1 = n-hits k 0 w by unfold r; omega] at done
  rw [date,show t+4*(k*n)+4*served k 0 w+δ-d.lo.val =
      t+4*w.length+δ+4*(k*(n-hits k 0 w))-d.lo.val by rw [Nat.mul_sub]; omega]
  exact ⟨done.stop,off.join done.before,done.rest⟩

end Pinwheel.Collective.Cadence
