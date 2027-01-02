import Pinwheel.Collective.FlowQuietPads

/-! The three consumers. Contact with the clock and grant
wire schedules a job announcement plus the fallback. A second
pair can launch a competing announcement. A final match queues a bit. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open Comparison (sink)
open CellRun

variable {a t u n k i f : Nat} {p : Program} {h : Execution a p}
  {j : BitVec 7} {r : Row} {g : Gate} {z : BitVec 3} {ops : List Instruction}

def find : Gate := {mask := 3, value := 1, budget := 218}

def findCode := find.code 292 ++ [(block 1 4).op,(delay 2 28 4).op,.halt]

def offer (i : Nat) : Gate :=
  {mask := 3, value := 2, budget := 254, high := Fin.ofNat 256 (9*i)}

def crewCode (i : Nat) := (offer i).code 297 ++ [(block 1 4).op,.halt]

def mark (u t : Nat) := During t u 4

theorem locate (s : Loaded h findCode 1) (y : Ready h find 292 u) :
    Sends h (mark (u+5)) (mark (u+37)) := by
  have start := Loaded.guard (g:=find) (f:=292)
    (ops:=[(block 1 4).op,(delay 2 28 4).op,.halt]) s (by decide) (by decide)
  have a0 : Next h (u+4) := start.next y rfl
  obtain ⟨b,d⟩ := constant (w:=4) (z:=1) a0.cut (s.atRow (i:=2) rfl) (by decide) (by decide)
  have c := delayed (d:=28) (w:=4) (z:=2) b (s.atRow (i:=3) rfl) (by decide) (by decide)
  have left := y.starts
  have right : u < 292+219 := y.within
  have end0 : Done h (u+41) := CellRun.finish s.toLaunch (t:=u+41) (j:=4) (by omega)
    c.cut.1 (s.atRow (i:=4) rfl)
  refine ⟨?_,u+41,by omega,end0⟩
  intro i
  rcases (by omega : i<u+5 ∨ (u+5≤i ∧ i<u+9) ∨ (u+9≤i ∧ i<u+37) ∨
    (u+37≤i ∧ i<u+41) ∨ i=u+41 ∨ u+41<i) with e|e|e|e|e|e
  · rw [a0.clear _ (Nat.zero_le i) e]
    simp [Shows,sink,mark,During] <;> omega
  · rw [d _ e.1 e.2]
    simp [Shows,sink,mark,During] <;> omega
  · rw [c.before _ e.1 e.2]
    simp [Shows,sink,mark,During] <;> omega
  · rw [c.drive _ e.1 e.2]
    simp [Shows,sink,mark,During] <;> omega
  · have last : (h.state (u+41)).pins = {} := c.clear
    rw [e,last]
    simp [Shows,mark,During] <;> omega
  rw [end0.after _ e]
  simp [Shows,mark,During] <;> omega

theorem compete (m : i < 3) (s : Loaded h (crewCode i) 1)
    (y : Ready h (offer i) 297 u) :
    Sends h (mark (u+5+9*i)) never := by
  have start := Loaded.guard (g:=offer i) (f:=297)
    (ops:=[(block 1 4).op,.halt]) s (by simp [offer]) (by simp [offer])
  have a0 := start.next y rfl
  have eq : (offer i).high.val = 9*i := by
    simp only [offer, Fin.val_ofNat]
    omega
  rw [eq] at a0
  obtain ⟨b,d⟩ := constant (w:=4) (z:=1) a0.cut (s.atRow (i:=2) rfl) (by decide) (by decide)
  have left := y.starts
  have right : u < 297+255 := y.within
  have end0 := CellRun.finish s.toLaunch (by omega : 90 ≤ u+4+9*i+4)
    b.1 (s.atRow (i:=3) rfl)
  refine ⟨?_,u+4+9*i+4,by omega,end0⟩
  intro k
  by_cases first : k < u+5+9*i
  · rw [a0.clear k (by omega) (by omega)]
    simp [Shows,sink,mark,never,During] <;> omega
  by_cases last : u+4+9*i+4 < k
  · rw [end0.after _ last]
    simp [Shows,mark,never,During] <;> omega
  rw [d k (by omega) (by omega)]
  simp [Shows,sink,mark,never,During] <;> omega

theorem capture (s : Loaded h readCode 1) (y : Ready h reader 302 u) :
    Sends h never never ∧ Recorded h u (h.input u).rawInputs[1] := by
  have start := Loaded.guard (g:=reader) (f:=302) (ops:=[.halt]) s (by decide) (by decide)
  have rec0 := CellRun.read start (s.atRow (i:=2) rfl) y
  have right : u < 302+250 := y.within
  refine ⟨⟨?_,u+4,by omega,rec0.2.2.1⟩,rec0⟩
  intro i
  by_cases e : i < u+5
  · rw [rec0.2.2.2.1 i (by omega) e]
    simp [Shows,sink,never]
  rw [rec0.2.2.1.after i (by omega)]
  simp [Shows,never]

end Machine

end Pinwheel.Collective.Flow.Quiet
