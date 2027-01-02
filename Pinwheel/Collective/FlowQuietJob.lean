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
variable {e : Graph} {x : Request} {v : Copy} {route : Route e}

theorem suffix (s : Loaded h (jobCode k v) n) (limits : 90 ≤ t ∧ t ≤ 447)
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

theorem emits (n0 : Next h t) (limits : 90 ≤ t ∧ t ≤ 447) (s : Loaded h (jobCode k v) n) :
    Sends h (forward t) (repeatAt v t) := by
  have c : Pulse h 2 v.mask t 29 7 := delayed n0.cut (s.atRow (i:=2) rfl)
    (by decide) (by decide)
  obtain ⟨end0,rest⟩ := suffix s limits c
  refine ⟨?_,end0⟩
  intro i
  rcases (by omega : i<t+1 ∨ (t+1≤i ∧ i<t+30) ∨
    (t+30≤i ∧ i<t+37) ∨ i=t+37 ∨ t+37<i) with b|b|b|b|b
  · rw [n0.clear _ (Nat.zero_le i) b]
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
    (s : Loaded h (jobCode k v) (x k).toNat) (sense : Listens h route x k) :
    Sends h (announce route x k) (inhibit route x k) := by
  rw [grant,copy l]
  exact emits (launch small s sense) (bidTime small) s

end Machine

end Pinwheel.Collective.Flow.Quiet
