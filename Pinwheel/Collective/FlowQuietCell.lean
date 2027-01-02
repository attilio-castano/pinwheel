import Pinwheel.Collective.Detectors
import Pinwheel.Collective.FlowTransfer

/-! Shared phase rules for pulse rows, finite guards and repeated
streams. Drive only lows, send no TX and omit last-cell overrides.
The optional receive samples input 1. Empty is required up to the
single possible capture. Each statement uses the Ready step rules. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace CellRun
open Program.StreamingReady
open Pipeline (Execution ticking sampling)
open Comparison (Fetch sink)

structure Row where
  low : Fin 256 := 0
  high : Fin 256 := 0
  base : BitVec 3 := 0
  top : BitVec 3 := 0
  stream : Bool := true
  test : Option Guard := none
  receive : Bool := false

def Row.cell (r : Row) : Cell :=
  {lowPins := sink r.base, highPins := sink r.top, lowDuration := r.low,
   highDuration := r.high, receive := r.receive, rxInput := if r.receive then 1 else 0}

def Row.op (r : Row) : Instruction :=
  if r.stream then .stream r.cell r.test else .pulse r.cell

def Cut (s : State a) (j : BitVec 7) (n : Nat) :=
  Fetch s j ∧ s.remaining.toNat = n ∧ Comparison.Empty s

def At (s : State a) (r : Row) (j : BitVec 7) (n : Nat) (ph : Phase) (z : BitVec 3) :=
  s.phase = ph ∧ s.pc = j ∧ s.current = r.op ∧ s.remaining.toNat = n ∧
    s.pins = sink z ∧ Comparison.Empty s

def Stage (s : State a) (r : Row) (j : BitVec 7) (n : Nat) (ph : Phase)
    (z : BitVec 3) (k : Nat) :=
  At s r j n ph z ∧ s.countdown.toNat = k

def Drives (h : Execution a p) (z : BitVec 3) (t u : Nat) :=
  ∀ i, t ≤ i → i < u → (h.state i).pins = sink z

variable {a t u n k i : Nat} {p : Program} {h : Execution a p}
  {j : BitVec 7} {r : Row} {ph : Phase} {z : BitVec 3}

theorem begin (ok : Signal.Accepted h t n) (idle : p.idle = {}) :
    Cut (h.state (t+1)) 0 n ∧ (h.state (t+1)).pins = {} := by
  rw [h.transition]
  simp [Program.StreamingReady.step,(h.runtime _).1,ok.cmd,ok.ok,Cut,Fetch,Comparison.Empty,State.start,
    Program.Streaming.Queue.empty_contents,ok.size,idle]

theorem fetch (h0 : Cut (h.state t) j n) (row : p.fetch j.toNat = some r.op)
    (live : r.stream → 0 < n) :
    At (h.state (t+1)) r j n .boundary r.base := by
  obtain ⟨⟨phase,pc⟩,count,e⟩ := h0
  have on : (h.state t).phase.busy := by simp [phase,Phase.busy]
  have keep := e.noPush (d:=h) on (by simp [State.captures,phase])
  rw [ticking h on] at keep ⊢
  cases active : r.stream
  · simp [At,Comparison.Empty,clock,engine,phase,pc,row,count,e.1,e.2.1,Row.op,active,Row.cell]
    exact keep
  have nz : (h.state t).remaining ≠ 0#16 := by
    intro v
    have := live active
    simp [v] at count
    omega
  simp [At,Comparison.Empty,clock,engine,phase,pc,row,count,e.1,e.2.1,Row.op,active,Row.cell,
    nz,Program.Streaming.Cell.basePins,sink]
  exact keep

theorem skip (h0 : Cut (h.state t) j 0) (row : p.fetch j.toNat = some r.op)
    (active : r.stream) :
    Cut (h.state (t+1)) (j+1) 0 ∧ (h.state (t+1)).pins = (h.state t).pins := by
  obtain ⟨⟨phase,pc⟩,count,e⟩ := h0
  have zero : (h.state t).remaining = 0 := BitVec.eq_of_toNat_eq count
  have on : (h.state t).phase.busy := by simp [phase,Phase.busy]
  have keep := e.noPush (d:=h) on (by simp [State.captures,phase])
  rw [ticking h on] at keep ⊢
  simp [Cut,Fetch,Comparison.Empty,clock,engine,phase,pc,row,zero,e.1,e.2.1,Row.op,active]
  exact keep

theorem reserve (b : At (h.state t) r j n .boundary r.base) :
    Stage (h.state (t+1)) r j n .low r.base r.low.val := by
  obtain ⟨phase,pc,op,count,_,e⟩ := b
  have on : (h.state t).phase.busy := by simp [phase,Phase.busy]
  have keep := e.noPush (d:=h) on (by simp [State.captures,phase])
  rw [ticking h on] at keep ⊢
  cases active : r.stream
  all_goals simp [Stage,At,Comparison.Empty,clock,engine,phase,pc,op,count,e.1,e.2.1,Row.op,
    active,Row.cell,State.canReserve,State.txReady,State.rxReady,Instruction.isStream,Instruction.cell,
    Program.Streaming.Cell.dataPins,Program.Streaming.Cell.basePins,sink,e.room]
  all_goals exact keep

theorem down (b : Stage (h.state t) r j n ph z (k+1))
    (side : ph = .low ∨ ph = .high) : Stage (h.state (t+1)) r j n ph z k := by
  obtain ⟨⟨phase,pc,op,count,pins,e⟩,cd⟩ := b
  have on : (h.state t).phase.busy := by rw [phase]; rcases side with rfl | rfl <;> rfl
  have nz : (h.state t).countdown ≠ 0#8 := fun eq => by simp [eq] at cd
  have keep := e.noPush (d:=h) on (by rcases side with rfl|rfl <;> simp [State.captures,phase,nz])
  have y := BitVec.toNat_sub_of_le (x:=(h.state t).countdown) (y:=1#8)
    (by change 1 ≤ (h.state t).countdown.toNat; omega)
  rw [ticking h on] at keep ⊢
  rcases side with rfl|rfl
  all_goals simp [Stage,At,Comparison.Empty,clock,engine,phase,pc,op,count,pins,e.1,e.2.1,nz,y,cd]
  all_goals exact keep

theorem hold (b : Stage (h.state t) r j n ph z k)
    (side : ph = .low ∨ ph = .high) :
    Drives h z t (t+k+1) ∧ Stage (h.state (t+k)) r j n ph z 0 := by
  have now := b.1.2.2.2.2.1
  induction k generalizing t
  · exact ⟨fun i m l => by rwa [show i=t by omega],b⟩
  rename_i k ih
  have u := down b side
  obtain ⟨m,l⟩ := ih u u.1.2.2.2.2.1
  rw [show t+(k+1)=t+1+k by omega]
  refine ⟨?_,l⟩
  intro i lo hi
  rcases Nat.eq_or_lt_of_le lo with rfl|a0
  · exact now
  exact m _ a0 hi

end CellRun

end Pinwheel.Collective.Flow.Quiet
