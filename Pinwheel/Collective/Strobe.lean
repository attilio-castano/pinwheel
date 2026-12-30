import Pinwheel.Collective.AlignmentSuppliers

/-! A common physical implementation of the veto, traversal and retiming cells. An
ordinary Ready execution is sufficient. The input is sampled two clocks early. -/
namespace Pinwheel.Collective.Strobe

open Program.StreamingReady Pipeline
open Feedback.Drain (Fell)

variable {bus t f i j n k m : Nat} {p : Program} {h : Execution bus p}

structure Shape where
  pulse : Pins
  rest : Pins
  sense : Bool

def guardFor (sense : Bool) : Guard := {mask := 3, expected := if sense then 3 else 2}

def Shape.word (g : Shape) (low : Fin 256 := 3) : Instruction :=
  .stream {lowDuration := low, lowPins := g.pulse, highPins := g.rest} (some (guardFor g.sense))

def veto : Shape := ⟨{enabled := 7}, {}, true⟩
def relay : Shape := ⟨{enabled := 7}, {}, false⟩
def dual : Shape := ⟨{enabled := 2}, {enabled := 1}, true⟩

def contact (h : Execution bus p) (t : Nat) (sense := true) :=
  (guardFor sense).matches (h.input t).rawInputs

def Active (g : Shape) (s : State bus) (phase : Phase) (n : Nat)
    (pins : Pins) (d : BitVec 8 := 0) (low : Fin 256 := 3) :=
  s.current = g.word low ∧ s.pc = 0 ∧ s.phase = phase ∧ s.remaining.toNat = n ∧
  s.countdown = d ∧ s.pins = pins

def Waiting (g : Shape) (h : Execution bus p) (t n : Nat) (low : Fin 256 := 3) :=
  Active g (h.state (t+2)) .waiting n g.rest 0 low

variable {g : Shape} {low : Fin 256}

theorem words :
    encode veto.word = 0x403c000001c00019#64 ∧ encode dual.word = 0x403c000010800019#64 ∧
    encode relay.word = 0x402c000001c00019#64 := by
  decide +kernel

theorem Waiting.pins (wait : Waiting g h t n low) : (h.state (t+2)).pins = g.rest := by
  exact wait.2.2.2.2.2

theorem Waiting.poll (wait : Waiting g h t n low) :
    Active g (h.state (t+3)) (if contact h t g.sense then .high else .waiting) n g.rest 0 low := by
  obtain ⟨op,pc,ph,rem,count,pins⟩ := wait
  rw [ticking h (t := t+2) (by simp [ph, Phase.busy])]
  cases ready : contact h t g.sense
  all_goals simp [contact,guardFor] at ready
  all_goals simp [Active, clock, engine, State.waitReady, ph, op, pc, rem, count, pins, sampling,
    Shape.word, Instruction.guard, ready, guardFor, Instruction.isStream, State.enterHigh, State.captureData,
    Instruction.cell, WaitLimit.expires, WaitLimit.poll]

theorem Active.next (active : Active g (h.state t) .high (n+2) g.rest 0 low) :
    Active g (h.state (t+1)) .boundary (n+1) g.pulse 0 low := by
  obtain ⟨op,pc,ph,rem,count,pins⟩ := active
  rw [ticking h (by simp [ph, Phase.busy])]
  have diff := BitVec.toNat_sub_of_le (x := (h.state t).remaining) (y := 1#16) (by
    change 1 ≤ (h.state t).remaining.toNat; omega)
  simp [Active, clock, engine, ph, count, op, pc, Shape.word, Instruction.isStream, Instruction.cell,
    Program.Streaming.Cell.basePins, State.lastCell, diff, rem]

theorem Active.reserve (active : Active g (h.state t) .boundary n g.pulse 0 low) :
    Active g (h.state (t+1)) .low n g.pulse (BitVec.ofNat 8 low.val) low := by
  obtain ⟨op,pc,ph,rem,count,pins⟩ := active
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [Active, clock, engine, ph, op, pc, rem, Shape.word, State.canReserve, State.txReady, State.rxReady,
    Instruction.isStream, Instruction.cell, Program.Streaming.Cell.basePins,
    Program.Streaming.Cell.dataPins]

theorem Active.decrement {d : BitVec 8} (active : Active g (h.state t) .low n g.pulse d low)
    (nonzero : d ≠ 0#8) : Active g (h.state (t+1)) .low n g.pulse (d-1) low := by
  obtain ⟨op,pc,ph,rem,count,pins⟩ := active
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [Active, clock, engine, ph, op, pc, rem, count, pins, nonzero]

theorem Active.back (active : Active g (h.state t) .low n g.pulse 0 low) :
    Active g (h.state (t+1)) .waiting n g.rest 0 low := by
  obtain ⟨op,pc,ph,rem,count,pins⟩ := active
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [Active, clock, engine, ph, op, pc, rem, count, Shape.word, State.highPins, State.lastCell,
    Instruction.isStream, Instruction.guard, Instruction.hasHighGuard, Instruction.cell, guardFor,
    Program.Streaming.Cell.basePins, Program.Streaming.Cell.dataPins, WaitLimit.initialCountdown]

theorem Active.train (active : Active g (h.state t) .boundary n g.pulse) :
    Active g (h.state (t+5)) .waiting n g.rest ∧
    ∀ i, t ≤ i → i < t+5 → (h.state i).pins = g.pulse := by
  have a := active.reserve
  have b := a.decrement (by decide)
  have c := b.decrement (by decide)
  have d := c.decrement (by decide)
  refine ⟨d.back, ?_⟩
  intro i lo hi
  have exactTimes : i = t ∨ i = t+1 ∨ i = t+2 ∨ i = t+3 ∨ i = t+4 := by omega
  rcases exactTimes with rfl|rfl|rfl|rfl|rfl
  · exact active.2.2.2.2.2
  · exact a.2.2.2.2.2
  · exact b.2.2.2.2.2
  · exact c.2.2.2.2.2
  exact d.2.2.2.2.2

theorem command (word : p.fetch 0 = some (g.word low))
    (cmd : (h.input t).command = 3) (ok : (h.state t).canStart (h.input t))
    (size : (h.input t).startCount.toNat = n+1) :
    Active g (h.state (t+2)) .boundary (n+1) g.pulse 0 low := by
  have start : h.state (t+1) = (h.state t).start p (h.input t) := by
    rw [h.transition]; simp [Program.StreamingReady.step, (h.runtime t).1, cmd, ok]
  have nz : (h.input t).startCount ≠ 0#16 := by intro z; simp [z] at size
  rw [ticking h (t := t+1) (by rw [start]; rfl), start]
  simp [Active,clock,engine,State.start,word,nz,size,Shape.word,Program.Streaming.Cell.basePins]

theorem Active.halt (active : Active g (h.state t) .high 1 g.rest 0 low) :
    Comparison.Fetch (h.state (t+1)) 1 ∧ (h.state (t+1)).pins = g.pulse := by
  obtain ⟨op,pc,ph,rem,count,pins⟩ := active
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [Comparison.Fetch, clock, engine, ph, count, op, pc, Shape.word, Instruction.isStream,
    Instruction.cell, Program.Streaming.Cell.basePins, State.lastCell, rem]

end Pinwheel.Collective.Strobe
