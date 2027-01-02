import Pinwheel.Collective.FlowQuietBid

/-! Two possible pads on each requester. A delayed duplicate
reaches a job two slots away without waking the one between them. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open Comparison (sink)
open CellRun

variable {a t u n k i f : Nat} {p : Program} {h : Execution a p}
  {j : BitVec 7} {r : Row} {g : Gate} {z : BitVec 3} {ops : List Instruction}

open Admit
variable {e : Graph} {x : Request} {v : Copy} {route : Route e} {dial : Dial}

/-- Moving an earlier instruction need not disturb the waveform
or the cursor just after this one. -/
theorem repay {d w b : Nat} (n0 : Next h f)
    (c : Pulse h 2 z f (d+b) w) (eq : f+b = t) :
    Drives h 0 0 (t+1) ∧ Pulse h 2 z t d w := by
  obtain ⟨before,on0,last,cut⟩ := c
  rw [show f+1+(d+b) = t+1+d by omega] at before on0 last cut
  refine ⟨?_,?_,on0,last,cut⟩
  · intro i lo hi
    by_cases e : i < f+1
    · exact n0.clear i lo e
    exact before i (by omega) (by omega)
  exact fun i lo hi => before i (by omega) hi

theorem suffix (s : Loaded h (jobCode k v dial) n) (limits : 90 ≤ t ∧ t ≤ 447)
    (c : Pulse h 2 v.mask t 29 7) :
    (∃ u < 580, Done h u) ∧
      ∀ i > t+37, Shows (h.state i).pins (forward t i) (repeatAt v t i) := by
  by_cases late : v = .later
  · subst v
    have d : Pulse h 3 2 (t+37) 28 7 := delayed c.cut
      (s.atRow (i:=3) rfl) (by decide) (by decide)
    have end0 : Done h (t+73) := CellRun.finish s.toLaunch (t:=t+73) (j:=4)
      (by omega) d.cut.1 (s.atRow (i:=4) rfl)
    refine ⟨⟨t+73,by omega,end0⟩,?_⟩
    intro i hi
    rcases (by omega : i<t+66 ∨ (t+66≤i ∧ i<t+73) ∨ i=t+73 ∨ t+73<i) with b|b|b|b
    · rw [d.before _ hi b]
      simp [Shows,sink,forward,repeatAt,During] <;> omega
    · rw [d.drive _ b.1 b.2]
      simp [Shows,sink,forward,repeatAt,During] <;> omega
    · have last : (h.state (t+73)).pins = {} := d.clear
      rw [b,last]
      simp [Shows,forward,repeatAt,During] <;> omega
    rw [end0.after _ b]
    simp [Shows,forward,repeatAt,During] <;> omega
  have end0 : Done h (t+37) := CellRun.finish s.toLaunch (t:=t+37) (j:=3)
    (by omega) c.cut.1 (s.atRow (i:=3) (by simp [jobCode,Gate.code,Copy.tail,late]))
  refine ⟨⟨t+37,by omega,end0⟩,?_⟩
  intro i hi
  rw [end0.after _ hi]
  simp [Shows,forward,repeatAt,During,late] <;> omega

theorem emits (n0 : Next h f) (timing : f+dial.refund k = t ∧
      2 ≤ 29 + dial.refund k ∧ 29 + dial.refund k ≤ 257)
    (limits : 90 ≤ t ∧ t ≤ 447) (s : Loaded h (jobCode k v dial) n) :
    Sends h (forward t) (repeatAt v t) := by
  have raw : Pulse h 2 v.mask f (29+dial.refund k) 7 := delayed n0.cut
    (s.atRow (i:=2) rfl) timing.2 (by decide)
  obtain ⟨clear,c⟩ := repay n0 raw timing.1
  obtain ⟨end0,rest⟩ := suffix s limits c
  refine ⟨?_,end0⟩
  intro i
  rcases (by omega : i<t+1 ∨ (t+1≤i ∧ i<t+30) ∨
    (t+30≤i ∧ i<t+37) ∨ i=t+37 ∨ t+37<i) with b|b|b|b|b
  · rw [clear _ (Nat.zero_le i) b]
    simp [Shows,sink,forward,repeatAt,During] <;> omega
  · rw [c.before _ b.1 b.2]
    simp [Shows,sink,forward,repeatAt,During] <;> omega
  · rw [c.drive _ b.1 b.2]
    cases v <;> simp [Shows,sink,forward,repeatAt,During,Copy.mask] <;> omega
  · have last : (h.state (t+37)).pins = {} := c.clear
    rw [b,last]
    simp [Shows,forward,repeatAt,During] <;> omega
  exact rest _ b

theorem job (small : k < 6) (l : linked e k v)
    (s : Loaded h (jobCode k v (route.dial k)) (x k).toNat) (sense : Listens h route x k) :
    Sends h (announce route x k) (inhibit route x k) := by
  rw [grant,copy l]
  exact emits (launch small s sense) (paid small) (bidTime small) s

end Machine

end Pinwheel.Collective.Flow.Quiet
