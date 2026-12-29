import Pinwheel.Collective.Pulse

/-! From an armed, preloaded pair of pins to the four-clock data waveform.
There is no guard on the data cells themselves. -/
namespace Pinwheel.Collective.Comparison

open Program.StreamingReady
open Pipeline

abbrev Sender (a : Nat) (lt eq : Bool) := Execution a (sender lt eq).program

variable {a t n : Nat} {lt eq b : Bool} {xs : List Bool} {h : Sender a lt eq}

def SourceArmed (h : Sender a lt eq) (t : Nat) (xs : List Bool) : Prop :=
  let s := h.state (t + 2)
  Emits h t [sink 7, sink 7] ∧
  s.phase = .waiting ∧ s.pc = 0 ∧ s.current = launch ∧ s.pins = sink 7 ∧
  s.remaining.toNat = xs.length ∧ Loaded s xs

def frame (lt b : Bool) : List Pins := [level b, level b, level b, level lt]

def payload (lt eq : Bool) (xs : List Bool) : List Pins :=
  List.replicate 4 (sink 7) ++ (level lt :: (xs.flatMap (frame lt) ++ closing eq))

private def Between (s : State a) (lt : Bool) (n : Nat) : Prop :=
  s.pins = level lt ∧
    if n = 0 then Fetch s 2
    else s.phase = .boundary ∧ s.pc = 1 ∧ s.current = .stream (data lt) none ∧ s.remaining.toNat = n

private def Active (s : State a) (lt b : Bool) (n : Nat) (ph : Phase) (d : BitVec 8) : Prop :=
  s.phase = ph ∧ s.pc = 1 ∧ s.current = .stream (data lt) none ∧ s.remaining.toNat = n ∧
  s.cellBit = b ∧ s.pins = level b ∧ s.countdown = d

private theorem launch_matches : ∀ y : BitVec 2, y[0] = false → launch.guard.matches y = true := by
  decide +kernel

private theorem beginData (pre : SourceArmed h t xs) (nonempty : xs ≠ [])
    (go : (h.input t).rawInputs[0] = false) :
    Emits h t (List.replicate 4 (sink 7)) ∧
    Between (h.state (t + 4)) lt xs.length ∧ Loaded (h.state (t + 4)) xs := by
  obtain ⟨idle, ph, pc, op, pins, len, loaded⟩ := pre
  have gateOpen : (h.state (t + 2)).waitReady = true := by
    rw [State.waitReady, op, sampling]
    exact launch_matches _ go
  have next : Fetch (h.state (t + 3)) 1 ∧ (h.state (t + 3)).remaining.toNat = xs.length ∧
      (h.state (t + 3)).pins = sink 7 := by
    rw [ticking h (t := t + 2) (by simp [ph, Phase.busy])]
    simp [Fetch, clock, engine, ph, gateOpen, pc, op, launch, Instruction.isStream, len, pins]
  have l₁ := Loaded.keep (h := h) loaded (by simp [ph, Phase.busy]) (by simp [ph])
  have l₂ := Loaded.keep (h := h) l₁ (by simp [next.1.1, Phase.busy]) (by simp [next.1.1])
  refine ⟨⟨idle.1, idle.2.1, pins, next.2.2, trivial⟩, ?_, l₂⟩
  have row : (sender lt eq).program.fetch 1 = some (.stream (data lt) none) :=
    (sender lt eq).program_fetch 1 (by simp [senderCode])
  have nz : (h.state (t + 3)).remaining ≠ 0#16 := by
    intro zero
    have length := next.2.1
    simp [zero] at length
    exact nonempty (List.length_eq_zero_iff.mp length.symm)
  rw [ticking h (t := t + 3) (by simp [next.1.1, Phase.busy])]
  simp [Between, clock, engine, next.1.1, next.1.2, next.2.1, nz, row, nonempty,
    Program.Streaming.Cell.basePins, data]

private theorem actual : ∀ lt high last b, (data lt).dataPins high last b = level b := by
  decide +kernel

private theorem cell (cut : Between (h.state t) lt (xs.length + 1))
    (load : Loaded (h.state t) (b :: xs)) :
    Emits h (t + 1) (frame lt b) ∧
    Between (h.state (t + 4)) lt xs.length ∧ Loaded (h.state (t + 4)) xs := by
  obtain ⟨_, state⟩ := cut
  rw [if_neg (Nat.succ_ne_zero _)] at state
  obtain ⟨ph, pc, op, rem⟩ := state
  obtain ⟨can, bit, rest⟩ := Loaded.consume (h := h) load ph
    (by simp [op, Instruction.isStream]) (by simp [op, Instruction.cell, data])
    (by simp [op, Instruction.cell, data])
  have low : Active (h.state (t + 1)) lt b (xs.length + 1) .low 0 := by
    rw [ticking h (by simp [ph, Phase.busy])]
    simp [Active, clock, engine, ph, can, pc, op, bit, rem, Instruction.cell,
      Instruction.isStream, actual, show (data lt).transmit = true from rfl,
      show (data lt).lowDuration = 0 from rfl]
  obtain ⟨p₁, row₁, instr₁, rem₁, b₁, pins₁, zero₁⟩ := low
  have high : Active (h.state (t + 2)) lt b (xs.length + 1) .high 1 := by
    rw [ticking h (t := t + 1) (by simp [p₁, Phase.busy])]
    simp [Active, clock, engine, p₁, row₁, instr₁, rem₁, b₁, zero₁, Instruction.cell,
      Instruction.isStream, Instruction.hasHighGuard, actual, State.enterHigh, State.captureData,
      State.highPins, show (data lt).highDuration = 1 from rfl]
  obtain ⟨p₂, row₂, instr₂, rem₂, b₂, pins₂, one⟩ := high
  have last : Active (h.state (t + 3)) lt b (xs.length + 1) .high 0 := by
    rw [ticking h (t := t + 2) (by simp [p₂, Phase.busy])]
    simp [Active, clock, engine, p₂, row₂, instr₂, rem₂, b₂, pins₂, one]
  obtain ⟨p₃, row₃, instr₃, rem₃, _, pins₃, zero₃⟩ := last
  have l₂ := Loaded.keep (h := h) rest (by simp [p₁, Phase.busy]) (by simp [p₁])
  have l₃ := Loaded.keep (h := h) l₂ (by simp [p₂, Phase.busy]) (by simp [p₂])
  have l₄ := Loaded.keep (h := h) l₃ (by simp [p₃, Phase.busy]) (by simp [p₃])
  have lastBoundary : Between (h.state (t + 4)) lt xs.length := by
    rw [ticking h (t := t + 3) (by simp [p₃, Phase.busy])]
    have sub := BitVec.toNat_sub_of_le (x := (h.state (t + 3)).remaining) (y := 1#16) (by
      change 1 ≤ (h.state (t + 3)).remaining.toNat
      omega)
    cases len : xs.length
    all_goals simp [Between, Fetch, clock, engine, p₃, row₃, instr₃, sub, rem₃, zero₃, len,
      Instruction.cell, Instruction.isStream, Program.Streaming.Cell.basePins, data]
  exact ⟨⟨pins₁, pins₂, pins₃, lastBoundary.1, trivial⟩, lastBoundary, l₄⟩

private theorem transmit (xs : List Bool) (cut : Between (h.state t) lt xs.length)
    (load : Loaded (h.state t) xs) :
    Emits h (t + 1) (xs.flatMap (frame lt) ++ closing eq) ∧
    (h.state (t + 4 * xs.length + 16)).phase = .completed := by
  induction xs generalizing t
  · have endAt : Fetch (h.state t) 2 := cut.2
    exact emit_closing endAt
  rename_i x xs ih
  obtain ⟨first, next, rest⟩ := cell cut load
  obtain ⟨later, stop⟩ := ih next rest
  rw [List.flatMap_cons, List.append_assoc, List.length_cons, show t + 4 * (xs.length + 1) + 16 =
    t + 4 + 4 * xs.length + 16 by omega]
  exact ⟨first.append later, stop⟩

/-- A whole comparison operand, both closing pulses and the return to idle.
t is the raw sampling edge of the active-low start signal. -/
theorem sends (pre : SourceArmed h t xs) (nonempty : xs ≠ [])
    (go : (h.input t).rawInputs[0] = false) :
    Emits h t (payload lt eq xs) ∧
    (h.state (t + 4 * xs.length + 20)).phase = .completed := by
  obtain ⟨start, cut, loaded⟩ := beginData pre nonempty go
  obtain ⟨bits, finish⟩ := transmit xs cut loaded
  rw [show t + 4 * xs.length + 20 = t + 4 + 4 * xs.length + 16 by omega]
  exact ⟨start.append ⟨cut.1, bits⟩, finish⟩

end Pinwheel.Collective.Comparison
