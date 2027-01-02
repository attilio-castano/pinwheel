import Pinwheel.Collective.Carry
import Pinwheel.Collective.Pipeline

/-! The accumulating guard on chip C. Link the timing recurrence
to actual sampled-ready step histories, starting at the first raw
input of a prepared stream. The host does not supply carry. -/
namespace Pinwheel.Collective.Carry

open Program.StreamingReady Pipeline

def sense : Guard := {mask := 1, expected := 1}

def accumulate : Instruction :=
  .stream {lowDuration := 1, highDuration := 2, highPins := held} (some sense)

def helperCode : List Instruction := [.driveWait {} {mask := 2}, accumulate, .halt]

def helper : Compiled helperCode {} :=
  ⟨helperCode.map encode, by decide +kernel, rfl⟩

theorem helper_words :
    helper.words = [0x8000000000004, 0x4014000010001009, 2] := by decide +kernel

def released (q : Nat) : Bool := decide (1 ≤ q ∧ q ≤ 3)

def stage : Nat → Phase
  | 0 => .waiting
  | 1 | 2 => .low
  | 3 => .boundary
  | _ => .high

def down (q : Nat) : BitVec 8 := if q = 2 then 1 else BitVec.ofNat 8 (q-4)

/-- Index by the raw test t. The engine is two ticks ahead.
At phases 6, 5, 4 the previous match has already occurred but
the remaining count still includes this cell. -/
def Live (s : State a) (q n : Nat) : Prop :=
  s.current = accumulate ∧ s.pc = 1 ∧ q ≤ 6 ∧ s.phase = stage q ∧
  s.remaining.toNat = n + (if 4 ≤ q then 1 else 0) ∧
  s.countdown = down q ∧ s.pins = if released q then {} else held

abbrev Circuit (a : Nat) := Execution a helper.program

variable {a t q n : Nat} {h : Circuit a}

def input (h : Circuit a) (t : Nat) := sense.matches (h.input t).rawInputs

def next (q : Nat) (v : Bool) := if q == 0 && v then 6 else q-1

theorem tick (pos : 0 < n)
    (live : Live (h.state (t+2)) q ((q == 0 && input h t).toNat + n)) :
    Live (h.state (t+1+2)) (next q (input h t)) n := by
  obtain ⟨op, pc, bound, ph, rem, d, pins⟩ := live
  have busy : (h.state (t+2)).phase.busy := by rw [ph]; unfold stage; split <;> rfl
  rw [show t+1+2 = t+2+1 by omega, ticking h busy]
  have split : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [Live, next, clock, engine, op, pc, ph, d, pins, stage, down, released, accumulate,
    held, State.waitReady, Instruction.guard, Instruction.isStream, Instruction.hasHighGuard,
    State.highPins, Instruction.cell, State.lastCell, State.canReserve, State.txReady, State.rxReady,
    Program.Streaming.Cell.dataPins, Program.Streaming.Cell.basePins, sampling, input] at rem ⊢
  all_goals try omega
  case inr.inl => exact ⟨rem, rfl⟩
  cases bit : sense.matches (h.input t).rawInputs
  all_goals rw [bit] at rem
  all_goals simp [sense, State.enterHigh, State.captureData, op, pc, pins, WaitLimit.expires,
    WaitLimit.poll, released, held, accumulate, Instruction.cell] at rem ⊢
  all_goals omega

def Sees (h : Circuit a) (t : Nat) : List Bool → Prop
  | [] => True
  | x :: xs => input h t = x ∧ Sees h (t+1) xs

theorem Sees.append {xs ys : List Bool} (seen : Sees h t (xs ++ ys)) :
    Sees h t xs ∧ Sees h (t+xs.length) ys := by
  induction xs generalizing t
  · exact ⟨trivial, seen⟩
  rename_i x xs ih
  obtain ⟨head, tail⟩ := seen
  obtain ⟨f, s⟩ := ih tail
  refine ⟨⟨head, f⟩, ?_⟩
  simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using s

theorem advance {xs : List Bool} (seen : Sees h t xs) (pos : 0 < n)
    (live : Live (h.state (t+2)) q ((scan q xs).count+n)) :
    Live (h.state (t+xs.length+2)) (scan q xs).phase n := by
  induction xs generalizing t q
  · simpa [scan] using live
  rename_i x xs ih
  obtain ⟨head, tail⟩ := seen
  subst x
  simp only [scan, Nat.add_assoc] at live
  have step := tick (h := h) (t := t) (q := q) (n := (scan (next q (input h t)) xs).count + n)
    (by omega) live
  have after := ih tail step
  rw [List.length_cons, show t + (xs.length+1) = t+1+xs.length by omega]
  exact after

end Pinwheel.Collective.Carry
