import Pinwheel.Collective.FlowQuietTrainRun
import Pinwheel.Collective.FlowQuietVote

/-! Compile a first-match predicate into one silent, bounded guard.
All times in the interface refer to raw samples. No sample after
the first match participates in the result. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace CellRun
open Program.StreamingReady
open Pipeline (Execution ticking sampling)
open Comparison (Fetch sink)

variable {a t u n k i : Nat} {p : Program} {h : Execution a p}
  {j : BitVec 7} {r : Row} {ph : Phase} {z : BitVec 3}

structure Gate where
  mask : BitVec 2
  value : BitVec 2
  budget : Fin 255
  low : Fin 256 := 0
  high : Fin 256 := 0
  record : Bool := false

def Gate.test (g : Gate) : Guard := ⟨g.mask,g.value,.misses g.budget⟩

def Gate.row (g : Gate) : Row :=
  {low := g.low, high := g.high, test := some g.test, receive := g.record}

def Gate.sees (g : Gate) (h : Execution a p) (i : Nat) :=
  g.test.matches (h.input i).rawInputs

def Watch (h : Execution a p) (g : Gate) (t k : Nat) :=
  Stage (h.state (t+2)) g.row 1 1 .waiting 0 k

variable {g : Gate} {f : Nat} {P : Nat → Prop}

theorem poll (b : Stage (h.state (t+1)) g.row 1 1 .low 0 0) :
    Watch h g t g.budget.val := by
  obtain ⟨⟨phase,pc,op,count,_,e⟩,cd⟩ := b
  have on : (h.state (t+1)).phase.busy := by simp [phase,Phase.busy]
  have zero : (h.state (t+1)).countdown = 0 := BitVec.eq_of_toNat_eq cd
  have keep := e.noPush (d:=h) on (by simp [State.captures,phase,op,Gate.row,Row.op,
    Instruction.hasHighGuard])
  unfold Watch
  rw [ticking h on] at keep ⊢
  simp [Stage,At,Comparison.Empty,clock,engine,phase,pc,op,count,e.1,e.2.1,
    zero,Gate.row,Row.op,Row.cell,Gate.test,Instruction.hasHighGuard,Instruction.guard,
    Instruction.cell,Instruction.isStream,State.highPins,Program.Streaming.Cell.dataPins,
    Program.Streaming.Cell.basePins,sink,WaitLimit.initialCountdown]
  exact ⟨keep,by omega⟩

theorem seen (w : Watch h g t k) :
    (h.state (t+2)).waitReady = g.sees h t := by
  rw [State.waitReady,w.1.2.2.1,sampling]
  rfl

theorem later (w : Watch h g t (k+1)) (no : ¬g.sees h t) :
    Watch h g (t+1) k := by
  have miss := (seen w).trans (Bool.eq_false_iff.mpr no)
  obtain ⟨⟨phase,pc,op,count,pins,e⟩,cd⟩ := w
  have on : (h.state (t+2)).phase.busy := by simp [phase,Phase.busy]
  have keep := e.noPush (d:=h) on (by simp [State.captures,phase,miss])
  have nz : (h.state (t+2)).countdown ≠ 0#8 := fun eq => by simp [eq] at cd
  have y := BitVec.toNat_sub_of_le (x:=(h.state (t+2)).countdown) (y:=1#8)
    (by change 1 ≤ (h.state (t+2)).countdown.toNat; omega)
  unfold Watch
  rw [ticking h on] at keep ⊢
  simp [Stage,At,Comparison.Empty,clock,engine,phase,pc,op,count,pins,e.1,e.2.1,
    miss,nz,cd,y,Gate.row,Row.op,Instruction.guard,Gate.test,WaitLimit.expires,WaitLimit.poll]
  exact keep

def Ready (h : Execution a p) (g : Gate) (f u : Nat) :=
  Hit (fun i => g.sees h i) f (g.budget.val+1) u

def Senses (h : Execution a p) (g : Gate) (P : Nat → Prop) (f u : Nat) :=
  ∀ i, f ≤ i → i ≤ u → (g.sees h i ↔ P i)

theorem Ready.of (w : Hit P f (g.budget.val+1) u) (sense : Senses h g P f u) :
    Ready h g f u := by
  refine ⟨w.starts,w.within,(sense _ w.starts (Nat.le_refl _)).mpr w.accepts,?_⟩
  intro i lo hi seen
  exact w.earlier i lo hi ((sense i lo (Nat.le_of_lt hi)).mp seen)

theorem Watch.test (w : Watch h g f g.budget.val) (y : Ready h g f u)
    (le : f+k ≤ u) : Watch h g (f+k) (g.budget.val-k) := by
  induction k
  · simpa using w
  rename_i k ih
  have a := ih (by omega)
  have hi := y.within
  rw [show g.budget.val-k=g.budget.val-(k+1)+1 by omega] at a
  exact later a (y.earlier (f+k) (by omega) (by omega))

theorem checked (w : Watch h g f g.budget.val) (y : Ready h g f u) :
    Watch h g u (g.budget.val-(u-f)) ∧ Drives h 0 (f+2) (u+3) := by
  have v (i : Nat) (lo : f ≤ i) (hi : i ≤ u) :
      Watch h g i (g.budget.val-(i-f)) := by
    have z := w.test (k:=i-f) y (by omega)
    rwa [Nat.add_sub_of_le lo] at z
  refine ⟨v _ y.starts (Nat.le_refl _),?_⟩
  intro i lo hi
  have atTick := v (i-2) (by omega) (by omega)
  unfold Watch at atTick
  rw [Nat.sub_add_cancel (by omega : 2 ≤ i)] at atTick
  exact atTick.1.2.2.2.2.1

end CellRun

end Pinwheel.Collective.Flow.Quiet
