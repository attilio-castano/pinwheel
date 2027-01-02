import Pinwheel.Collective.FlowDateProbe
import Pinwheel.Collective.FlowReturnPick
import Pinwheel.Collective.SelfClockByte

/-! The selected slot is followed by a two-tick low on the output pin. -/
namespace Pinwheel.Collective.Flow.Return

open Line

variable {d u c b w x j k n t a : Nat} {g : Nat → Nat → Prop}
variable {hit : Bool} {lag : Nat → Nat}
open Program.StreamingReady Pipeline Signal
variable {f i s : Nat} {p : Program} {h : Execution a p}

def expect (hit : Bool) : BitVec 2 := if hit then 2 else 3

structure Adapter (hit : Bool) (h : Execution a p) (f : Nat) : Prop where
  start : Accepted h f 1
  guard : p.fetch 0 = some (watch 3 (expect hit))
  drive : p.fetch 1 = some (.driveWait (active 1) {})
  halt : p.fetch 2 = some .halt
  idle : p.idle = {}

def Wired (h : Execution a p) (d n u w : Nat) (g : Nat → Nat → Prop)
    (lag : Nat → Nat) (start stop : Nat) := ∀ t ≤ stop, ∃ (low tick : Bool),
  (h.input (start+t)).rawInputs = SelfClock.raw (!low) tick ∧
  (low = true ↔ On 12 d w g (12*n+u+t)) ∧ (tick = true ↔ strobe lag t)

theorem Wired.senseAt (m : Wired h d n u w g lag s b) (i0 : i ≤ b) :
    Sense 3 (expect hit) h (s+i) ↔ meet hit d n u w g lag i := by
  obtain ⟨low,tick,wire,level,clock⟩ := m i i0
  rw [Sense,wire,meet,←clock,←level]
  cases hit <;> cases low <;> cases tick <;> unfold sense <;> decide +kernel

theorem Adapter.close (inst : Adapter hit h f) (cut : Rank.Fetch (h.state (t+4)) 1) :
    Drives h 1 (t+5) (t+7) ∧ (h.state (t+6)).phase.busy ∧ Rank.Rest (h.state (t+7)) := by
  have start : Comparison.Fetch (h.state (t+3+1)) 1 :=
    ⟨cut.1,BitVec.eq_of_toNat_eq cut.2⟩
  have v := Pipeline.delay start inst.drive
  obtain ⟨idle,phase⟩ := Comparison.halts v.fetch inst.halt
  exact ⟨fun i l r => v.drive i l (by omega),by rw [v.fetch.1]; rfl,Or.inl phase, idle.trans inst.idle⟩

theorem Adapter.driveAt (inst : Adapter hit h f) (le : f+2 ≤ t)
    (yes : Sense 3 (expect hit) h t)
    (no : ∀ i, f+2 ≤ i → i < t → Sense 3 (expect hit) h i = false) :
    Sends h 1 (f+1) (t+5) 2 := by
  have boot := inst.start.boot inst.guard inst.idle
  obtain ⟨last,pre⟩ := boot.start.until le no
  obtain ⟨cut,quiet⟩ := last.end yes
  obtain ⟨drive,busy,rest⟩ := inst.close cut
  refine ⟨?_,drive,?_,rest⟩
  · intro i a b
    by_cases e : i=f+1
    · rw [e,boot.quiet]; rfl
    by_cases y : i<t
    · exact pre i (by omega) y
    exact quiet i (by omega) b
  rwa [show t+5+2-1=t+6 by omega]

theorem Adapter.pulse (inst : Adapter hit h f)
    (r : Reads hit d n u c w g k) (l : ∀ j, lag j ≤ c) (small : c < 12)
    (wire : Wired h d n u w g lag (f+2) (12*k+lag k)) :
    Sends h 1 (f+1) (f+2+(12*k+lag k)+5) 2 := by
  have x := r.first l small
  apply inst.driveAt (by omega)
  · exact (wire.senseAt (Nat.le_refl _)).mpr x.1
  intro i lo hi
  apply Bool.eq_false_iff.mpr
  intro a
  apply x.2 (i-(f+2)) (by omega)
  apply (wire.senseAt (by omega)).mp
  rwa [Nat.add_sub_of_le lo]

end Pinwheel.Collective.Flow.Return
