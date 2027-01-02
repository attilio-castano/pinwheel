import Pinwheel.Collective.FlowQuietActors

/-! One counted strobe row opens seven vacancy checks.
The clean-up wake-up is on another pad. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open Comparison (sink)
open CellRun

variable {a t u n k i f : Nat} {p : Program} {h : Execution a p}
  {j : BitVec 7} {r : Row} {g : Gate} {z : BitVec 3} {ops : List Instruction}

def ticks : Row := {low := 33, top := 1}
def clockCode := [(block 0 165).op,ticks.op,(delay 2 39 4).op,.halt]

theorem strobes : strobe 0 t ↔
    257 ≤ t ∧ t < 509 ∧ 35 ≤ (t-257)%36 := by
  unfold strobe slot
  simp only [Fin.val_zero]
  constructor
  · rintro ⟨k,h,e⟩
    omega
  intro y
  exact ⟨(t-257)/36,by omega,by omega⟩

theorem clock (s : Loaded h clockCode 7) :
    Sends h (strobe 0) (mark 549) := by
  obtain ⟨b,d⟩ := Loaded.arm (f:=165) (ops:=[ticks.op,(delay 2 39 4).op,.halt]) s
    (by decide) (by decide)
  have m : Series h ticks 1 257 7 :=
    stream (r:=ticks) b (s.atRow (i:=1) rfl) (by decide) rfl rfl rfl
  have n0 : Pulse h 2 2 509 39 4 :=
    delayed m.tail (s.atRow (i:=2) rfl) (by decide) (by decide)
  have done : Done h 553 := CellRun.finish s.toLaunch (j:=3) (by decide : 90 ≤ 553)
    n0.cut.1 (s.atRow (i:=3) rfl)
  refine ⟨?_,553,by decide,done⟩
  intro t
  rw [strobes]
  rcases (by omega : t<257 ∨ (257 ≤ t ∧ t<509) ∨ t=509 ∨
    (510 ≤ t ∧ t<549) ∨ (549 ≤ t ∧ t<553) ∨ t=553 ∨ 553<t) with e|e|e|e|e|e|e
  · rw [d _ (by omega) e]
    simp [Shows,sink,mark,During] <;> omega
  · rw [m.point e.1 e.2]
    change Shows (sink (if (t-257)%36 < 35 then 0 else 1)) _ _
    split <;> simp [Shows,sink,mark,During] <;> omega
  · have c : (h.state 509).pins = {} := m.last
    rw [e,c]
    simp [Shows,mark,During]
  · rw [n0.before _ e.1 e.2]
    simp [Shows,sink,mark,During] <;> omega
  · rw [n0.drive _ e.1 e.2]
    simp [Shows,sink,mark,During] <;> omega
  · have c : (h.state 553).pins = {} := n0.clear
    rw [e,c]
    simp [Shows,mark,During]
  rw [done.after _ e]
  simp [Shows,mark,During] <;> omega

end Machine

end Pinwheel.Collective.Flow.Quiet
