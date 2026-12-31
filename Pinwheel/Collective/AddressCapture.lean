import Pinwheel.Collective.AddressTail
import Pinwheel.Collective.Sense
import Pinwheel.Collective.AlternateExport

/-! Read the data input on the first open tick of the address pin.
All data before and after that tick may be arbitrary. -/
namespace Pinwheel.Collective.Address

open Classical Program.StreamingReady Pipeline Skew Team
open Strobe hiding hits
open Options (hits)
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}

def pick : Sensor := {guard := {mask := 2, expected := 2}, receive := true}

structure Request (h : Execution bus p) (f : Nat) : Prop where
  cmd : (h.input f).command = 3
  ok : (h.state f).canStart (h.input f)
  one : (h.input f).startCount = 1
  word : p.fetch 0 = some pick.read
  stop : Alignment.Final h (f+1)

structure Capture (h : Execution bus p) (f t : Nat) (b : Bool) : Prop where
  first : Match h pick.guard (f+2) t
  evt : (h.state (t+2)).rxEvent = [b]
  fifo : (h.state (t+3)).rx.Contents [Comparison.bit b]
  halt : (h.state (t+5)).phase = .completed
  run : pick.Result h 0 (f+2) t

variable {bit : Bool}

theorem accepted (go : Request h f) : Single h (f+1) 0 := by
  constructor
  all_goals rw [h.transition]
  all_goals simp [Program.StreamingReady.step,(h.runtime f).1, go.cmd,go.ok,State.start,
    Comparison.Fetch,Comparison.Empty,go.one,Program.Streaming.Queue.empty_contents]

theorem pack : ∀ a b, pick.guard.matches (Feedback.PairClock.pack a b) = b ∧
    (Feedback.PairClock.pack a b)[0] = a := by
  decide +kernel

theorem take (go : Request h f) (link : Linked h x y (f+2))
    (late : f+2 ≤ t) (seen : y t) (no : ∀ i, f+2 ≤ i → i < t → ¬ y i) :
    Capture h f t (decide (x t)) := by
  have first : Match h pick.guard (f+2) t := by
    refine ⟨late,?_,?_⟩
    · rw [link t (by omega),(pack _ _).1,decide_eq_true seen]
    intro i lo hi
    rw [link i (by omega),(pack _ _).1,decide_eq_false (no _ lo hi)]
  have start := accepted go
  have ready := (Sensor.arm (s := pick) start.cut go.word start.one start.empty).2.2
  have result := Sensor.run ready rfl first
  obtain ⟨evt,fifo⟩ := result.records rfl
  rw [link t (by omega),(pack _ _).2] at evt fifo
  exact ⟨first,evt,fifo,(Comparison.halts result.fetch go.stop.last).2,result⟩

end Pinwheel.Collective.Address
