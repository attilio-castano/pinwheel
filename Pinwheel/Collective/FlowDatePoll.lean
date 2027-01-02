import Pinwheel.Collective.FlowDatePulse

/-! An ordinary one-credit guard can accept the first opening and emit a fresh pulse. -/
namespace Pinwheel.Collective.Flow.Signal

open Program.StreamingReady Pipeline
open Rank (Fetch Rest)

variable {a t s i j b n u f : Nat} {p : Program} {h : Execution a p}
  {r : Fin 256} {z : BitVec 3}
variable {c v : BitVec 2} {stage : Phase}

def compare (c v : BitVec 2) : Guard := {mask := c, expected := v}
def watch (c v : BitVec 2) : Instruction := .stream {} (some (compare c v))

def Sense (c v : BitVec 2) (h : Execution a p) (t : Nat) :=
  (compare c v).matches (h.input t).rawInputs

def PhaseAt (c v : BitVec 2) (x : State a) (ph : Phase) :=
  x.current = watch c v ∧ x.pc = 0 ∧ x.phase = ph ∧
  x.remaining = 1 ∧ x.countdown = 0 ∧ x.pins = {}

structure Ready (c v : BitVec 2) (h : Execution a p) (t : Nat) : Prop where
  now : (h.state t).pins = {}
  soon : (h.state (t+1)).pins = {}
  armed : PhaseAt c v (h.state (t+2)) .waiting

structure Boot (c v : BitVec 2) (h : Execution a p) (f : Nat) : Prop where
  row : p.fetch 0 = some (watch c v)
  first : Fetch (h.state (f+1)) 0
  credit : (h.state (f+1)).remaining = 1
  clear : (h.state (f+1)).countdown = 0
  quiet : (h.state (f+1)).pins = {}

theorem Boot.start (a0 : Boot c v h f) : Ready c v h (f+2) := by
  have ph := a0.first.1
  have pc : (h.state (f+1)).pc = 0 := BitVec.eq_of_toNat_eq a0.first.2
  have y : PhaseAt c v (h.state (f+2)) .boundary := by
    rw [show f+2=f+1+1 by omega,ticking h (by simp [ph,Phase.busy])]
    simp [PhaseAt,clock,engine,ph,pc,a0.row,a0.clear,a0.credit,watch,Program.Streaming.Cell.basePins]
  have b : PhaseAt c v (h.state (f+3)) .low := by
    obtain ⟨op,j,e,r,_,_⟩ := y
    rw [show f+3=f+2+1 by omega,ticking h (by simp [e,Phase.busy])]
    simp [PhaseAt,clock,engine,op,e,j,r,watch,State.canReserve,State.txReady,State.rxReady,
    Instruction.isStream,Instruction.cell,State.lastCell,Program.Streaming.Cell.dataPins,Program.Streaming.Cell.basePins]
  refine ⟨y.2.2.2.2.2,b.2.2.2.2.2,?_⟩
  obtain ⟨op,j,e,r,cd,_⟩ := b
  rw [show f+2+2=f+3+1 by omega,ticking h (by simp [e,Phase.busy])]
  simp [PhaseAt,clock,engine,op,e,j,r,cd,watch,State.highPins,Instruction.guard,Instruction.hasHighGuard,
  Instruction.isStream,Instruction.cell,State.lastCell,Program.Streaming.Cell.dataPins,
  Program.Streaming.Cell.basePins,WaitLimit.initialCountdown,compare]

theorem Ready.poll (q : Ready c v h t) :
    PhaseAt c v (h.state (t+3)) (if Sense c v h t then .high else .waiting) := by
  obtain ⟨op,pc,ph,m,cd,pins⟩ := q.armed
  rw [ticking h (t:=t+2) (by simp [ph,Phase.busy])]
  cases y : Sense c v h t <;> simp [Sense,compare] at y
  all_goals simp [PhaseAt,clock,engine,State.waitReady,ph,op,pc,m,cd,pins,sampling,
  watch,Instruction.guard,y,compare,Instruction.isStream,State.enterHigh,State.captureData,
  Instruction.cell,WaitLimit.expires,WaitLimit.poll]

theorem Ready.until (q : Ready c v h f) (le : f ≤ t)
    (e : ∀ i, f ≤ i → i < t → Sense c v h i = false) :
    Ready c v h t ∧ Drives h 0 f t := by
  induction le
  · exact ⟨q,fun i x y => by omega⟩
  rename_i j le ih
  obtain ⟨b,y⟩ := ih (fun i l m => e i l (by omega))
  have s := b.poll
  rw [e j le (by omega)] at s
  refine ⟨⟨b.soon,b.armed.2.2.2.2.2,s⟩,?_⟩
  intro i z x
  by_cases t : i < j
  · exact y i z t
  rw [show i = j by omega,b.now]; rfl

theorem Ready.end (q : Ready c v h t) (hit : Sense c v h t) :
    Fetch (h.state (t+4)) 1 ∧ Drives h 0 t (t+5) := by
  have y : PhaseAt c v (h.state (t+3)) .high := by simpa [hit] using q.poll
  obtain ⟨op,pc,ph,rem,cd,pin⟩ := y
  have b : Fetch (h.state (t+4)) 1 ∧ (h.state (t+4)).pins = {} := by
    rw [show t+4=t+3+1 by omega,ticking h (by simp [ph,Phase.busy])]
    simp [Fetch,clock,engine,ph,op,pc,rem,cd,watch,Instruction.isStream,
    Instruction.cell,State.lastCell,Program.Streaming.Cell.basePins]
  refine ⟨b.1,?_⟩
  intro i lo hi
  rcases (by omega : i=t ∨ i=t+1 ∨ i=t+2 ∨ i=t+3 ∨ i=t+4) with h0|h1|h2|h3|h4
  · rw [h0,q.now]; rfl
  · rw [h1,q.soon]; rfl
  · rw [h2,q.armed.2.2.2.2.2]; rfl
  · rw [h3,pin]; rfl
  rw [h4,b.2]; rfl

end Pinwheel.Collective.Flow.Signal
