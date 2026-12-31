import Pinwheel.Collective.TallyEmit
import Pinwheel.Collective.MeterSupply

/-! The sender. Every member uses the same two instructions and the same idle sink. -/
namespace Pinwheel.Collective.Tally

open Histogram Program.StreamingReady Pipeline

variable {a f t n i j : Nat} {p : Program} {h : Execution a p}
variable {w : List Mask} {u : List Bool} {xs : List Slot}

def source : Cell := {highDuration := 1,transmit := true,txEnableMode := true,txInvert := true}

def drive (b : Bool) : Pins := if b then held else {}

structure Send (h : Execution a p) (f t : Nat) (u : List Bool) : Prop where
  feed : Meter.Feed h source f t u
  halt : p.fetch 1 = some .halt
  idle : p.idle = held
  rest : ∀ i, t+4*u.length ≤ i → (h.input i).command ≠ 3

theorem pins (b l : Bool) :
    Span.pins source l b = [drive b,drive b,drive b,{}] := by
  cases b <;> cases l <;> rfl

theorem size : Span.size source = 4 := by
  rfl

theorem Send.before (s : Send h f t u) (lo : f+2 ≤ i) (hi : i < t) :
    (h.state i).pins = drive false := by
  rw [(s.feed.park lo hi).2]
  cases decide (u.length = 1) <;> rfl

theorem Send.during (s : Send h f t u) (hi : i < (emit u).length) :
    (h.state (t+i)).pins = drive (emit u)[i] := by
  have blocks := hi
  rw [emitWidth] at blocks
  have hj : i/4 < u.length := by omega
  have out := (s.feed.sent rfl rfl).1 (i/4) hj
  rw [size,pins] at out
  have step := out.get (i%4) (by simp; omega)
  have wire := emitGet u hj (show i%4 < 4 by omega)
  rw [show 4*(i/4)+i%4 = i by omega,List.getElem?_eq_getElem hi,Option.some.injEq] at wire
  rw [show t+4*(i/4)+i%4=t+i by omega] at step
  rw [wire,step]
  have rem : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 := by omega
  rcases rem with q|q|q|q <;> simp [q,drive]

theorem Send.after (s : Send h f t u) (lo : t+(emit u).length ≤ i) :
    (h.state i).pins = drive true := by
  have := s.feed.lead
  rw [emitWidth] at lo
  have eq : Meter.last source t u.length+1 = t+4*u.length := by rw [Meter.last,size]; omega
  rw [s.feed.rest rfl rfl s.halt (by omega) (fun i hi _ => s.rest i (by omega)),s.idle]
  rfl

end Pinwheel.Collective.Tally
