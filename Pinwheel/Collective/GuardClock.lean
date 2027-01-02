import Pinwheel.Collective.Fuel
import Pinwheel.Collective.Pipeline

/-! From an unbounded, guarded Ready stream to the phase recurrence.
The guard has no TX or RX in this cell. The standard profile holds line 0
low on HIGH. The single-step proof also permits arbitrary pin masks. Index a phase by the raw test,
two clocks before the decision in the engine. -/
namespace Pinwheel.Collective.Cycle

open Program.StreamingReady Pipeline

structure Profile where
  lo : Fin 256
  hi : Fin 256
  mask : BitVec 2
  value : BitVec 2

namespace Profile

def stride (c : Profile) := c.lo.val + c.hi.val + 4
def guard (c : Profile) : Guard := {mask := c.mask, expected := c.value}

def instruction (c : Profile) : Instruction :=
  .stream {lowDuration := c.lo, highDuration := c.hi, highPins := held} (some c.guard)

def releases (c : Profile) (q : Nat) := decide (1 ≤ q ∧ q ≤ c.lo.val+2)

def stage (c : Profile) (q : Nat) :=
  if q = 0 then Phase.waiting
  else if q ≤ c.lo.val+1 then .low
  else if q = c.lo.val+2 then .boundary
  else .high

def down (c : Profile) (q : Nat) :=
  if q ≤ c.lo.val+1 then q-1 else q-(c.lo.val+3)

def live (c : Profile) (s : State a) (q n : Nat) : Prop :=
  s.current = c.instruction ∧ q < c.stride ∧ s.phase = c.stage q ∧
  s.remaining.toNat = n + (if c.lo.val+3 ≤ q then 1 else 0) ∧
  s.countdown.toNat = c.down q ∧ s.pins = if c.releases q then {} else held

variable {a t q n : Nat} {p : Program} {h : Execution a p} {c : Profile}

def matchAt (c : Profile) (h : Execution a p) (t : Nat) :=
  c.guard.matches (h.input t).rawInputs

private theorem decrease {x : BitVec 8} (pos : 1 ≤ x.toNat) :
    x ≠ 0#8 ∧ (x-1#8).toNat = x.toNat-1 := by
  refine ⟨?_, BitVec.toNat_sub_of_le (y := 1#8) pos⟩
  intro zero
  subst x
  simp at pos

/-- Generalize the output pins without changing the countdown or guard. -/
def instructionWith (c : Profile) (base top : Pins) : Instruction :=
  .stream {lowDuration := c.lo, highDuration := c.hi, lowPins := base, highPins := top}
    (some c.guard)

def liveWith (c : Profile) (base top : Pins) (s : State a) (q n : Nat) : Prop :=
  s.current = c.instructionWith base top ∧ q < c.stride ∧ s.phase = c.stage q ∧
  s.remaining.toNat = n + (if c.lo.val+3 ≤ q then 1 else 0) ∧
  s.countdown.toNat = c.down q ∧ s.pins = if c.releases q then base else top

/-- The engine decrements the physical remaining count at the end
of high. A logical hit consumes its credit as soon as it matches. -/
theorem advanceWith {base top : Pins} (spare : q = c.lo.val+3 → 0 < n)
    (ok : c.liveWith base top (h.state (t+2)) q ((q == 0 && c.matchAt h t).toNat+n)) :
    c.liveWith base top (h.state (t+1+2)) (tick c.stride q (c.matchAt h t)) n := by
  obtain ⟨op, bound, ph, rem, cd, pins⟩ := ok
  have busy : (h.state (t+2)).phase.busy := by rw [ph]; unfold stage; repeat' first | split | rfl
  rw [show t+1+2 = t+2+1 by omega, ticking h busy]
  by_cases z : q = 0
  · subst q
    have v : (h.state (t+2)).countdown = 0 := BitVec.eq_of_toNat_eq (by simpa [down] using cd)
    cases bit : c.matchAt h t
    all_goals rw [bit] at rem
    all_goals unfold matchAt guard at bit
    all_goals simp [liveWith, tick, clock, engine, op, ph, pins, down, v, stage,
      stride, releases, instructionWith, State.waitReady, Instruction.guard, Instruction.isStream,
      sampling, bit, State.enterHigh, State.captureData, Instruction.cell, guard, WaitLimit.expires,
      WaitLimit.poll] at rem ⊢
    all_goals grind
  have reg : tick c.stride q (c.matchAt h t) = q-1 := by simp [tick, z]
  rw [reg]
  simp [show (q == 0) = false by simp [z]] at rem
  by_cases low : q ≤ c.lo.val+1
  · rw [stage, if_neg z, if_pos low] at ph
    rw [down, if_pos low] at cd
    by_cases last : q = 1
    · subst q
      have v : (h.state (t+2)).countdown = 0 := BitVec.eq_of_toNat_eq cd
      simp [liveWith, clock, engine, op, ph, v, stage, down, releases, stride, instructionWith,
        State.highPins, State.lastCell, Instruction.guard, Instruction.isStream,
        Instruction.hasHighGuard, Instruction.cell, guard, WaitLimit.initialCountdown,
        Program.Streaming.Cell.dataPins, Program.Streaming.Cell.basePins] at rem ⊢
      exact rem
    obtain ⟨nz, sub⟩ := decrease (x := (h.state (t+2)).countdown) (by omega)
    simp [liveWith, clock, engine, op, ph, nz, sub, cd, pins, stage, down, releases]
    grind
  rw [stage, if_neg z, if_neg low] at ph
  rw [down, if_neg low] at cd
  by_cases boundary : q = c.lo.val+2
  · rw [if_pos boundary] at ph
    subst q
    simp [liveWith, clock, engine, op, ph, stage, down, releases, stride, instructionWith,
      State.canReserve, State.txReady, State.rxReady, Instruction.isStream,
      Instruction.cell, State.lastCell, Program.Streaming.Cell.dataPins,
      Program.Streaming.Cell.basePins] at rem ⊢
    omega
  rw [if_neg boundary] at ph
  rw [if_pos (show c.lo.val+3 ≤ q by omega)] at rem
  by_cases last : q = c.lo.val+3
  · subst q
    have zero : (h.state (t+2)).countdown = 0#8 :=
      BitVec.eq_of_toNat_eq (by simpa using cd)
    have sub := BitVec.toNat_sub_of_le (x := (h.state (t+2)).remaining) (y := 1#16)
      (by change 1 ≤ (h.state (t+2)).remaining.toNat; omega)
    simp [liveWith, clock, engine, op, ph, zero, sub, stage, down, releases, stride, instructionWith,
      rem, Instruction.isStream, Instruction.cell, State.lastCell,
      Program.Streaming.Cell.basePins]
    omega
  obtain ⟨nz, sub⟩ := decrease (x := (h.state (t+2)).countdown) (by omega)
  simp [liveWith, clock, engine, op, ph, nz, sub, cd, pins, stage, down, releases]
  grind

theorem advance (pos : 0 < n)
    (ok : c.live (h.state (t+2)) q ((q == 0 && c.matchAt h t).toNat+n)) :
    c.live (h.state (t+1+2)) (tick c.stride q (c.matchAt h t)) n := by
  exact advanceWith (base := {}) (top := held) (fun _ => pos) ok

def sees (c : Profile) (h : Execution a p) (t : Nat) : List Bool → Prop
  | [] => True
  | x :: xs => c.matchAt h t = x ∧ c.sees h (t+1) xs

theorem run {xs : List Bool} (seen : c.sees h t xs)
    (ok : c.live (h.state (t+2)) q (hits c.stride q xs + n)) (pos : 0 < n) :
    c.live (h.state (t+xs.length+2)) (act c.stride xs q) n := by
  induction xs generalizing t q
  · simpa [hits] using ok
  rename_i x xs ih
  obtain ⟨head, tail⟩ := seen
  subst x
  simp only [hits, Nat.add_assoc] at ok
  have after := advance (h := h) (t := t) (c := c)
    (n := hits c.stride (tick c.stride q (c.matchAt h t)) xs + n) (by omega) ok
  rw [List.length_cons, show t + (xs.length+1) = t+1+xs.length by omega, cons]
  exact ih tail after

theorem observed {xs : List Bool} (seen : c.sees h t xs)
    (ok : c.live (h.state (t+2)) q n) (fuel : Enough c.stride q n xs.length) :
    (h.state (t+xs.length+2)).pins =
      if c.releases (act c.stride xs q) then {} else held := by
  have lt := spare ok.2.1 fuel
  rw [show n = hits c.stride q xs + (n - hits c.stride q xs) by omega] at ok
  exact (run seen ok (by omega)).2.2.2.2.2

theorem beginStream {gate : Guard} {initial : Pins} (row : p.fetch 1 = some c.instruction)
    (wait : (h.state (t+2)).current = .driveWait initial gate)
    (phase : (h.state (t+2)).phase = .waiting) (pc : (h.state (t+2)).pc = 0)
    (rem : (h.state (t+2)).remaining.toNat = n) (pos : 0 < n)
    (launch : gate.matches (h.input t).rawInputs = true) :
    c.live (h.state (t+4)) (c.lo.val+2) n := by
  have fetch : (h.state (t+3)).phase = .fetch := by
    rw [ticking h (t := t+2) (by simp [phase, Phase.busy])]
    simp [clock, engine, phase, wait, State.waitReady, Instruction.guard, sampling,
      launch, Instruction.isStream]
  have nz : (h.state (t+2)).remaining ≠ 0#16 := by
    intro zero
    rw [zero] at rem
    simp at rem
    omega
  rw [ticking h (t := t+3) (by simp [fetch, Phase.busy]), ticking h (t := t+2)
    (by simp [phase, Phase.busy])]
  simp [live, clock, engine, phase, wait, State.waitReady, Instruction.guard, sampling,
    launch, Instruction.isStream, pc, row, nz, rem, instruction, stage, down, releases, stride,
    Program.Streaming.Cell.basePins]
  omega

theorem startup (ready : c.live (h.state (t+2+2)) (c.lo.val+2) n) (pos : 0 < n) :
    (h.state (t+4)).pins = {} ∧ (h.state (t+5)).pins = {} ∧
      c.live (h.state (t+4+2)) c.lo.val n := by
  have beginLow := advance (c := c) (t := t+2) (q := c.lo.val+2) (h := h) pos
    (by simpa using ready)
  simp [tick] at beginLow
  have next := advance (c := c) (t := t+3) (q := c.lo.val+1) (h := h) pos
    (by simpa using beginLow)
  simp [tick] at next
  refine ⟨?_, ?_, next⟩
  · simpa [releases] using ready.2.2.2.2.2
  simpa [releases] using beginLow.2.2.2.2.2

end Profile

end Pinwheel.Collective.Cycle
