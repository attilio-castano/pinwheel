import Pinwheel.Collective.FlowDateSource
import Pinwheel.Collective.Sense

/-! Read a selected date with a single one-bit receive and no data TX. -/
namespace Pinwheel.Collective.Flow.Signal

open Program.StreamingReady Pipeline
open Rank (Fetch Rest)

variable {a t s i j b n u f : Nat} {p : Program} {h : Execution a p}
  {r : Fin 256} {z : BitVec 3}
open Cycle
variable {l : Fin 256} {q d e k : Nat}

structure Accepted (h : Execution a p) (f n : Nat) : Prop where
  cmd : (h.input f).command = 3
  ok : (h.state f).canStart (h.input f)
  size : (h.input f).startCount.toNat = n

def receiver : Sensor := {guard := compare 0 0, receive := true}

structure Captured (h : Execution a p) (t : Nat) (bit : Bool) : Prop where
  event : (h.state (t+2)).rxEvent = [bit]
  fifo : (h.state (t+3)).rx.Contents [Comparison.bit bit]
  halt : (h.state (t+5)).phase = .completed

theorem Accepted.launch (x : Accepted h f (n+1)) (row : p.fetch 0 = some (counting l))
    (idle : p.idle = {}) : Launch h l f n := by
  refine ⟨row,?_,?_,?_,?_⟩
  all_goals rw [h.transition]
  all_goals simp [Program.StreamingReady.step,(h.runtime f).1,x.cmd,x.ok,State.start,
    Fetch,x.size,idle]

theorem Accepted.boot (x : Accepted h f 1) (row : p.fetch 0 = some (watch c v))
    (idle : p.idle = {}) : Boot c v h f := by
  have one : (h.input f).startCount = 1 := BitVec.eq_of_toNat_eq x.size
  refine ⟨row,?_,?_,?_,?_⟩
  all_goals rw [h.transition]
  all_goals simp [Program.StreamingReady.step,(h.runtime f).1,x.cmd,x.ok,State.start,
    Fetch,one,idle]

theorem Accepted.single (x : Accepted h f 1) : Single h (f+1) 0 := by
  have one : (h.input f).startCount = 1 := BitVec.eq_of_toNat_eq x.size
  constructor
  all_goals rw [h.transition]
  all_goals simp [Program.StreamingReady.step,(h.runtime f).1,x.cmd,x.ok,State.start,
    Comparison.Fetch,Comparison.Empty,one,Program.Streaming.Queue.empty_contents]

theorem capture (x : Accepted h f 1) (row : p.fetch 0 = some receiver.read)
    (last : p.fetch 1 = some .halt) : Captured h (f+2) (h.input (f+2)).rawInputs[0] := by
  have start := x.single
  have ready := (Sensor.arm (s:=receiver) start.cut row start.one start.empty).2.2
  have y : Match h receiver.guard (f+2) (f+2) := by
    refine ⟨Nat.le_refl _,?_,fun _ a b => by omega⟩
    simp [receiver,compare,Guard.matches]
  have result := Sensor.run ready rfl y
  obtain ⟨evt,fifo⟩ := result.records rfl
  exact ⟨evt,fifo,(Comparison.halts result.fetch last).2⟩

theorem equal (b : u+d < q) (t0 : t=s+q*(k+1)-1) :
    (s+q*j+u ≤ t ∧ t < s+q*j+u+(q+d)) ↔ j=k := by
  rw [Nat.mul_succ] at t0
  constructor
  · rintro ⟨lo,hi⟩
    rcases Nat.lt_trichotomy j k with a|a|a
    · have y := Nat.mul_le_mul_left q a; rw [Nat.mul_succ] at y; omega
    · exact a
    have y := Nat.mul_le_mul_left q a; rw [Nat.mul_succ] at y; omega
  intro e
  subst j
  omega

theorem probe (x : Accepted h f 1) (row : p.fetch 0 = some receiver.read)
    (last : p.fetch 1 = some .halt)
    (b : u+d < q) (t0 : f+2=s+q*(k+1)-1)
    (pin : (h.input (f+2)).rawInputs[0] = false ↔
      s+q*j+u ≤ f+2 ∧ f+2 < s+q*j+u+(q+d)) :
    Captured h (f+2) (decide (j≠k)) := by
  have a := capture x row last
  rw [equal b t0] at pin
  by_cases e : j=k
  · simpa [e,pin.mpr e] using a
  have hi : (h.input (f+2)).rawInputs[0] = true := by
    cases h0 : (h.input (f+2)).rawInputs[0]
    · exact False.elim (e (pin.mp h0))
    rfl
  simpa [hi,e] using a

end Pinwheel.Collective.Flow.Signal
