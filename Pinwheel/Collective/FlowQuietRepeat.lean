import Pinwheel.Collective.FlowQuietCell

/-! The same phase rules give one pulse, a programmable
clock or a periodic table. Durations include the boundary tick,
and exclude the final fetch that restores LOW. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace CellRun
open Program.StreamingReady
open Pipeline (Execution ticking sampling)
open Comparison (Fetch sink)

variable {a t u n k i : Nat} {p : Program} {h : Execution a p}
  {j : BitVec 7} {r : Row} {ph : Phase} {z : BitVec 3}

def Row.period (r : Row) := r.low.val + r.high.val + 3

def Row.firstHigh (r : Row) (t : Nat) := t+r.low.val+2

def Cycle (h : Execution a p) (r : Row) (t : Nat) :=
  Drives h r.base t (r.firstHigh t) ∧ Drives h r.top (r.firstHigh t) (t+r.period)

theorem bottom (b : At (h.state t) r j n .boundary r.base) :
    Drives h r.base t (r.firstHigh t) ∧
    Stage (h.state (t+1+r.low.val)) r j n .low r.base 0 := by
  obtain ⟨lo,q⟩ := hold (reserve b) (Or.inl rfl)
  refine ⟨?_,q⟩
  intro i left right
  rcases Nat.eq_or_lt_of_le left with eq|a0
  · rw [← eq]
    exact b.2.2.2.2.1
  unfold Row.firstHigh at right
  exact lo _ a0 (by omega)

theorem upper (b : Stage (h.state t) r j n .low r.base 0)
    (plain : r.test = none) (silent : r.receive = false) :
    Stage (h.state (t+1)) r j n .high r.top r.high.val := by
  obtain ⟨⟨phase,pc,op,count,_,e⟩,cd⟩ := b
  have on : (h.state t).phase.busy := by simp [phase,Phase.busy]
  have zero : (h.state t).countdown = 0 := BitVec.eq_of_toNat_eq cd
  have keep := e.noPush (d:=h) on (by cases a0 : r.stream <;>
    simp [State.captures,op,Row.op,a0,Instruction.cell,Row.cell,silent])
  rw [ticking h on] at keep ⊢
  cases active : r.stream
  all_goals simp [Stage,At,Comparison.Empty,clock,engine,phase,pc,op,count,e.1,e.2.1,zero,
    Row.op,active,Row.cell,State.enterHigh,State.highPins,State.captureData,State.captures,plain,
    silent,Instruction.hasHighGuard,Instruction.isStream,Instruction.cell,
    Program.Streaming.Cell.basePins,Program.Streaming.Cell.dataPins,sink]
  all_goals exact keep

theorem exit (b : Stage (h.state t) r j n .high r.top 0)
    (last : r.stream → n=1) :
    Cut (h.state (t+1)) (j+1) (n-r.stream.toNat) ∧ (h.state (t+1)).pins = sink r.base := by
  obtain ⟨⟨phase,pc,op,count,_,e⟩,cd⟩ := b
  have on : (h.state t).phase.busy := by simp [phase,Phase.busy]
  have zero : (h.state t).countdown = 0 := BitVec.eq_of_toNat_eq cd
  have keep := e.noPush (d:=h) on (by simp [State.captures,phase])
  rw [ticking h on] at keep ⊢
  cases active : r.stream
  · simp [Cut,Fetch,Comparison.Empty,clock,engine,phase,pc,op,count,e.1,e.2.1,zero,
      Row.op,active,Row.cell,Instruction.isStream,Instruction.cell,Program.Streaming.Cell.basePins,sink]
    exact keep
  have one := last active
  have rem : (h.state t).remaining = 1 := BitVec.eq_of_toNat_eq (count.trans one)
  simp [Cut,Fetch,Comparison.Empty,clock,engine,phase,pc,op,one,rem,e.1,e.2.1,zero,
    Row.op,active,Row.cell,Instruction.isStream,Instruction.cell,Program.Streaming.Cell.basePins,sink]
  exact keep

theorem again (b : Stage (h.state t) r j (n+2) .high r.top 0)
    (active : r.stream) :
    At (h.state (t+1)) r j (n+1) .boundary r.base := by
  obtain ⟨⟨phase,pc,op,count,_,e⟩,cd⟩ := b
  have on : (h.state t).phase.busy := by simp [phase,Phase.busy]
  have zero : (h.state t).countdown = 0 := BitVec.eq_of_toNat_eq cd
  have keep := e.noPush (d:=h) on (by simp [State.captures,phase])
  rw [ticking h on] at keep ⊢
  have y := BitVec.toNat_sub_of_le (x:=(h.state t).remaining) (y:=1#16)
    (by change 1 ≤ (h.state t).remaining.toNat; omega)
  simp [At,Comparison.Empty,clock,engine,phase,pc,op,count,y,e.1,e.2.1,zero,
    Row.op,active,Row.cell,Instruction.isStream,Instruction.cell,Program.Streaming.Cell.basePins,sink]
  exact keep

theorem period (b : At (h.state t) r j n .boundary r.base)
    (plain : r.test = none) (silent : r.receive = false) :
    Cycle h r t ∧ Stage (h.state (t+r.period-1)) r j n .high r.top 0 := by
  obtain ⟨lo,base⟩ := bottom b
  obtain ⟨hi,next⟩ := hold (upper base plain silent) (Or.inr rfl)
  unfold Cycle Row.firstHigh Row.period
  rw [show t+r.low.val+2 = t+1+r.low.val+1 by omega,
    show t+(r.low.val+r.high.val+3)= t+1+r.low.val+1+r.high.val+1 by omega,
    Nat.add_sub_cancel]
  unfold Row.firstHigh at lo
  rw [show t+r.low.val+2 = t+1+r.low.val+1 by omega] at lo
  exact ⟨⟨lo,hi⟩,next⟩

theorem once (b : At (h.state t) r j n .boundary r.base)
    (plain : r.test = none) (silent : r.receive = false) (last : r.stream → n=1) :
    Cycle h r t ∧ Cut (h.state (t+r.period)) (j+1) (n-r.stream.toNat) ∧
      (h.state (t+r.period)).pins = sink r.base := by
  obtain ⟨c,y⟩ := period b plain silent
  have z := exit y last
  rw [Nat.sub_add_cancel (by unfold Row.period; omega : 1 ≤ t+r.period)] at z
  exact ⟨c,z⟩

structure Series (h : Execution a p) (r : Row) (j : BitVec 7) (t n : Nat) : Prop where
  cycles : ∀ i < n, Cycle h r (t+r.period*i)
  tail : Cut (h.state (t+r.period*n)) (j+1) 0
  last : (h.state (t+r.period*n)).pins = sink r.base

theorem series (b : At (h.state t) r j (n+1) .boundary r.base)
    (plain : r.test = none) (silent : r.receive = false) (active : r.stream) :
    Series h r j t (n+1) := by
  induction n generalizing t
  · obtain ⟨c,y,z⟩ := once b plain silent (fun _ => rfl)
    simp only [active,Bool.toNat_true,Nat.sub_self] at y
    refine ⟨?_,by simpa using y,by simpa using z⟩
    intro i hi
    have e : i = 0 := by omega
    simpa [e] using c
  rename_i n ih
  obtain ⟨c,y⟩ := period b plain silent
  have m := again y active
  rw [Nat.sub_add_cancel (by unfold Row.period; omega : 1 ≤ t+r.period)] at m
  obtain ⟨d,tail,last⟩ := ih m
  have shift (i : Nat) : t+r.period*(i+1) = t+r.period+r.period*i := by rw [Nat.mul_succ]; omega
  refine ⟨?_,by rw [shift]; exact tail,by rw [shift]; exact last⟩
  intro i hi
  cases i
  · simpa using c
  rename_i i
  rw [shift]
  exact d i (by omega)

end CellRun

end Pinwheel.Collective.Flow.Quiet
