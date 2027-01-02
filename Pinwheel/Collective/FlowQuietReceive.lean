import Pinwheel.Collective.FlowQuietAwait

/-! One RX bit without TX, taken at a bounded match on the
other input. The queued bit is the old raw level and survives
completion until the host resumes service. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace CellRun
open Program.StreamingReady
open Pipeline (Execution ticking sampling)
open Comparison (Fetch sink)

variable {a t u n k i : Nat} {p : Program} {h : Execution a p}
  {j : BitVec 7} {r : Row} {ph : Phase} {z : BitVec 3}

def reader : Gate := {mask := 1, value := 0, budget := 249, record := true}

def readCode : List Instruction := reader.code 302 ++ [.halt]

def holds (h : Execution a p) (t : Nat) (b : Bool) :=
  (h.state t).rx.Contents [Comparison.bit b]

def idleHost (h : Execution a p) (t u : Nat) :=
  ∀ i, t ≤ i → i < u → (h.input i).command = 0 ∧ (h.input i).rxPop = false

def Recorded (h : Execution a p) (t : Nat) (b : Bool) :=
  (h.state (t+2)).rxEvent = [b] ∧ holds h (t+3) b ∧
    Done h (t+4) ∧ Drives h 0 0 (t+5) ∧
    ∀ u ≥ t+3, idleHost h (t+3) u → holds h u b

variable {b : Bool}

theorem save (w : Watch h reader t k) (yes : reader.sees h t) :
    (h.state (t+2)).rxEvent = [(h.input t).rawInputs[1]] ∧
      holds h (t+3) (h.input t).rawInputs[1] := by
  have matched := (seen w).trans yes
  obtain ⟨⟨phase,_,op,count,_,e⟩,_⟩ := w
  have rem : (h.state (t+2)).remaining = 1 := BitVec.eq_of_toNat_eq count
  let word := Comparison.bit (h.input t).rawInputs[1]
  have cap : (h.state (t+2)).rxEvent = [(h.input t).rawInputs[1]] ∧
      (h.state (t+2)).enginePush = some word := by
    simp [State.rxEvent,State.captures,sampling,phase,op,rem,e.1,e.2.1,matched,reader,Gate.row,
      Row.op,Row.cell,Instruction.isStream,Instruction.cell,State.enginePush,State.emittingCapture,
      State.timedOut,State.capturedWord,word,Comparison.bit]
    split <;> rfl
  refine ⟨cap.1,?_⟩
  have tick := e.2.2.tick _ _ (some word) ((h.state (t+2)).hostPop (h.input (t+2)))
  unfold holds
  rw [ticking h (by simp [phase,Phase.busy])]
  change ((h.state (t+2)).rx.tick _ _).Contents [word]
  rw [cap.2]
  simpa [Program.Streaming.Queue.traceTick,Program.Streaming.Queue.willPush,e.room] using tick

theorem keep (now : holds h t b)
    (quiet : (h.input t).command = 0 ∧ (h.input t).rxPop = false)
    (phase : (h.state t).phase = .high ∨ (h.state t).phase = .fetch ∨
      (h.state t).phase = .completed) :
    holds h (t+1) b := by
  have off : (h.state t).enginePush = none := by
    rcases phase with e|e|e <;> simp [State.enginePush,State.timedOut,State.emittingCapture,
      State.captures,e]
  have idle : (h.state t).hostPop (h.input t) = false := by simp [State.hostPop,quiet.2]
  have no : (h.state (t+1)).rx = (h.state t).rx := by
    rw [h.transition]
    simp [Program.StreamingReady.step,(h.runtime _).1,quiet.1,clock,off,idle]
    rfl
  unfold holds
  rw [no]
  exact now

theorem retained (atEnd : (h.state t).phase = .completed) (fifo : holds h t b)
    (le : t ≤ u) (quiet : idleHost h t u) :
    (h.state u).phase = .completed ∧ holds h u b := by
  induction le
  · exact ⟨atEnd,fifo⟩
  rename_i m after ih
  obtain ⟨ph,data⟩ := ih (fun i lo hi => quiet i lo (by omega))
  have z := quiet m after (by omega)
  refine ⟨?_,keep data z (Or.inr (Or.inr ph))⟩
  rw [h.transition]
  simp [Program.StreamingReady.step,(h.runtime _).1,z.1,clock,engine,ph]

theorem durable (high : (h.state t).phase = .high) (fetching : Fetch (h.state (t+1)) 2)
    (done : (h.state (t+2)).phase = .completed) (fifo : holds h t b)
    (le : t ≤ u) (quiet : idleHost h t u) : holds h u b := by
  by_cases a0 : t = u
  · exact a0 ▸ fifo
  have next := keep fifo (quiet _ (Nat.le_refl t) (by omega)) (Or.inl high)
  by_cases a1 : t+1=u
  · exact a1 ▸ next
  have final := keep next (quiet (t+1) (by omega) (by omega)) (Or.inr (Or.inl fetching.1))
  exact (retained done final (by omega : t+2 ≤ u) (fun i lo hi => quiet i (by omega) hi)).2

theorem close (w : Watch h reader t k) (yes : reader.sees h t) :
    (h.state (t+3)).phase = .high ∧ (h.state (t+3)).pins = {} ∧
      Fetch (h.state (t+4)) 2 ∧ (h.state (t+4)).pins = {} := by
  have hit := (seen w).trans yes
  obtain ⟨⟨phase,pc,op,count,pins,_⟩,_⟩ := w
  have top : (h.state (t+3)).phase = .high ∧ (h.state (t+3)).pc = 1 ∧
      (h.state (t+3)).remaining.toNat = 1 ∧ (h.state (t+3)).pins = {} ∧
      (h.state (t+3)).current = reader.row.op ∧ (h.state (t+3)).countdown = 0 := by
    rw [ticking h (by simp [phase,Phase.busy])]
    simp [clock,engine,phase,pc,op,hit,pins,count,State.enterHigh,State.captureData,reader,
      Gate.row,Row.op,Row.cell,Instruction.isStream,Instruction.cell,sink]
  obtain ⟨ph,j0,n0,dr,cur,zero⟩ := top
  refine ⟨ph,dr,?_⟩
  rw [ticking h (by simp [ph,Phase.busy])]
  simp [Fetch,clock,engine,ph,j0,n0,cur,zero,reader,Gate.row,Row.op,Row.cell,
    Instruction.isStream,Instruction.cell,Program.Streaming.Cell.basePins,sink]

theorem read (s : Scheduled h reader 302 1) (last : p.fetch 2 = some .halt)
    (y : Ready h reader 302 t) :
    Recorded h t (h.input t).rawInputs[1] := by
  obtain ⟨w,a0⟩ := s.boundary y
  obtain ⟨ev,fifo⟩ := save w y.accepts
  obtain ⟨top,dr,fetching,low⟩ := close w y.accepts
  have start := y.starts
  have done := finish s.run (by omega : 90 ≤ t+4) fetching last
  refine ⟨ev,fifo,done,?_,fun _ => durable top fetching done.completed fifo⟩
  intro i lo hi
  by_cases s0 : i < t+3
  · exact a0 i lo s0
  rcases (by omega : i=t+3 ∨ i=t+4) with e|e
  · rw [e,dr]; rfl
  rw [e,low]; rfl

end CellRun

end Pinwheel.Collective.Flow.Quiet
