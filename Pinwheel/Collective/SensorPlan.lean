import Pinwheel.Collective.SensorTap
import Pinwheel.Collective.SensorCompress

/-! One source language for a passive listener. Start immediately
from the first data rise, keep time from it, or reacquire rise 25.
Charge every sample, including any prefix in the same RX chunk. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady

inductive Reference | data | timer | edge deriving DecidableEq, Repr

def Reference.skip : Reference → Nat
  | .data => 24
  | _ => 0

def Reference.slip (ref : Reference) (extra : Nat) :=
  if ref = .edge then 0 else extra

def Reference.offset (ref : Reference) (extra : Nat) :=
  match ref with
  | .data => 0
  | .timer => 240
  | .edge => 240 + extra

structure Plan where
  ref : Reference
  first : Nat
  stride : Nat
  samples : Nat
  valid : (3 ≤ first ∧ first ≤ stride) ∧
    first-3 < 256 ∧ stride-first < 256 ∧
    0 < samples ∧ ref.skip+samples ≤ 32 ∧
    (ref = .data → stride = 10)

namespace Plan

variable (r : Plan)

def pick : Row :=
  {low := ⟨r.first-3,r.valid.2.1⟩, high := ⟨r.stride-r.first,r.valid.2.2.1⟩, receive := true}

def count := r.ref.skip+r.samples

def origin (t e : Nat) := t+r.ref.offset e

def stop (t e : Nat) := r.origin t e + 4 + r.pick.period*r.count + 1

def ask := times r.first r.stride r.count

def selection := times r.first r.stride r.samples

def word (x : Label) (e : Nat) :=
  (times r.first r.stride r.ref.skip).map (signal x 0 e) ++
  r.selection.map (delayed x (r.ref.slip e))

theorem shape : Feasible r.first r.stride := by
  exact r.valid.1

theorem firstTick : r.pick.low.val+3 = r.first := by
  have := r.valid.1.1
  simp only [pick]
  omega

theorem period : r.pick.period = r.stride := by
  have := r.valid.1
  simp only [pick,Row.period]
  omega

theorem size : 0 < r.count ∧ r.count ≤ 32 := by
  exact ⟨Nat.add_pos_right _ r.valid.2.2.2.1,r.valid.2.2.2.2.1⟩

theorem passive : r.pick.base = {} ∧ r.pick.top = {} := by
  exact ⟨rfl,rfl⟩

theorem startOf (e : Nat) :
    r.ref.offset e + r.stride*r.ref.skip = 240 + (if r.ref = .edge then e else 0) := by
  have h := r.valid.2.2.2.2.2
  cases k : r.ref
  · rw [h k]
    rfl
  all_goals rfl

theorem haltAt (t e : Nat) :
    r.stop t e = t+240+(if r.ref = .edge then e else 0)+r.stride*r.samples+5 := by
  rw [stop,origin,period,count,Nat.mul_add]
  have := r.startOf e
  omega

end Plan

end Pinwheel.Collective.Sensor
