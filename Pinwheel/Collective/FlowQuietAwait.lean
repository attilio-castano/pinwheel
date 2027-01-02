import Pinwheel.Collective.FlowQuietGuard

/-! Delay at the beginning, make one contact, then continue
at a time determined by that contact. A count of zero skips
the test. Both paths reach the same subsequent instruction. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace CellRun
open Program.StreamingReady
open Pipeline (Execution ticking sampling)
open Comparison (Fetch sink)

variable {a t u n k i : Nat} {p : Program} {h : Execution a p}
  {j : BitVec 7} {r : Row} {ph : Phase} {z : BitVec 3}

variable {g : Gate} {f : Nat} {P : Nat → Prop}

def Gate.lead (g : Gate) (f : Nat) := f-92-g.low.val

def Gate.code (g : Gate) (f : Nat) : List Instruction :=
  [(block 0 (g.lead f)).op,g.row.op]

structure Scheduled (h : Execution a p) (g : Gate) (f n : Nat) : Prop where
  run : Launch h n
  first : p.fetch 0 = some (block 0 (g.lead f)).op
  second : p.fetch 1 = some g.row.op
  early : 96+g.low.val ≤ f
  late : f ≤ 606+g.low.val

structure Next (h : Execution a p) (t : Nat) : Prop where
  cut : Cut (h.state t) 2 0
  clear : Drives h 0 0 (t+1)

theorem Scheduled.aligned (s : Scheduled h g f n) :
    Cut (h.state (91+g.lead f)) 1 n ∧ Drives h 0 0 (92+g.lead f) := by
  have a := s.early
  have b := s.late
  obtain ⟨cut,d⟩ := lead (w:=g.lead f) s.run.accepted s.run.idle s.first
    (by unfold Gate.lead; omega) (by unfold Gate.lead; omega)
  refine ⟨cut,?_⟩
  intro i _ t
  by_cases e : i ≤ 90
  · exact s.run.before i e
  exact d i (by omega) t

theorem Scheduled.omit (s : Scheduled h g f 0) : Next h (92+g.lead f) := by
  obtain ⟨b,d⟩ := s.aligned
  obtain ⟨next,same⟩ := skip (r:=g.row) b s.second rfl
  rw [show 91+g.lead f+1=92+g.lead f by omega] at next same
  refine ⟨next,?_⟩
  intro i lo hi
  by_cases l : i < 92+g.lead f
  · exact d i lo l
  rw [show i=92+g.lead f by omega,same]
  exact d _ (by omega) (by omega)

theorem Scheduled.arm (s : Scheduled h g f 1) :
    Watch h g f g.budget.val ∧ Drives h 0 0 (f+2) := by
  obtain ⟨cut,d⟩ := s.aligned
  obtain ⟨wire,b⟩ := bottom (fetch (r:=g.row) cut s.second (fun _ => by decide))
  have e : 91+g.lead f+1+1+g.row.low.val = f+1 := by
    have a := s.early
    unfold Gate.lead Gate.row
    simp only
    omega
  rw [e] at b
  refine ⟨poll b,?_⟩
  intro i lo hi
  by_cases early : i < 92+g.lead f
  · exact d i lo early
  exact wire i (by omega) (by unfold Row.firstHigh; omega)

theorem Scheduled.boundary (s : Scheduled h g f 1) (y : Ready h g f u) :
    Watch h g u (g.budget.val-(u-f)) ∧ Drives h 0 0 (u+3) := by
  obtain ⟨w,a⟩ := s.arm
  obtain ⟨trial,b⟩ := checked w y
  refine ⟨trial,?_⟩
  intro i lo hi
  by_cases e : i < f+2
  · exact a _ lo e
  exact b i (by omega) hi

theorem respond (w : Watch h g t k) (yes : g.sees h t) (silent : g.record = false) :
    Stage (h.state (t+3)) g.row 1 1 .high 0 g.high.val := by
  have hit := (seen w).trans yes
  obtain ⟨⟨phase,pc,op,count,pins,e⟩,_⟩ := w
  have on : (h.state (t+2)).phase.busy := by simp [phase,Phase.busy]
  have keep := e.noPush (d:=h) on (by simp [State.captures,op,Gate.row,Row.op,
    Row.cell,Instruction.cell,silent])
  rw [ticking h on] at keep ⊢
  simp [Stage,At,Comparison.Empty,clock,engine,phase,pc,op,count,pins,e.1,e.2.1,hit,
    Gate.row,Row.op,Row.cell,Instruction.isStream,Instruction.cell,silent,
    State.enterHigh,State.captureData,State.captures]
  exact keep

theorem Scheduled.next (s : Scheduled h g f 1) (y : Ready h g f u)
    (silent : g.record = false) : Next h (u+4+g.high.val) := by
  obtain ⟨w,a⟩ := s.boundary y
  obtain ⟨high,x⟩ := hold (respond w y.accepts silent) (Or.inr rfl)
  obtain ⟨cut,last⟩ := exit x (by simp)
  rw [show u+4+g.high.val=u+3+g.high.val+1 by omega]
  refine ⟨?_,?_⟩
  · exact cut
  intro i lo hi
  by_cases z : i < u+3
  · exact a i lo z
  by_cases e : i = u+3+g.high.val+1
  · rw [e]
    exact last
  exact high i (by omega) (by omega)

end CellRun

end Pinwheel.Collective.Flow.Quiet
