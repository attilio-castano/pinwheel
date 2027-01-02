import Pinwheel.Collective.FlowQuietStrobe

/-! Seven bits per responder, including the two isolated veto
ticks inside the table and the third just before HALT. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open Comparison (sink)
open CellRun

variable {a t u n k i f : Nat} {p : Program} {h : Execution a p}
  {j : BitVec 7} {r : Row} {g : Gate} {z : BitVec 3} {ops : List Instruction}

def lowFor (x : Bool) : BitVec 3 := if x then 0 else 1

def head (bit : Nat → Bool) : Row :=
  {low := 201, high := 34, top := lowFor (bit 0)}

def pack (bit : Nat → Bool) (i : Nat) : Row :=
  {low := 34, high := 34, base := lowFor (bit i),
   top := lowFor (bit (i+1)), stream := false}

def rosterCode (bit : Nat → Bool) :=
  [(head bit).op,(pack bit 1).op,(pack bit 3).op,(pack bit 5).op,.halt]

variable {bit : Nat → Bool}

theorem uniqueRow (v : window n t) (w : window k t) : n = k := by
  unfold window During at v w
  omega

theorem vetoed (small : n ≤ 6) (v : window n t)
    (pin : (h.state t).pins = sink (lowFor (bit n))) :
    Shows (h.state t).pins (veto bit t) False := by
  have eq : veto bit t ↔ bit n = false := by
    constructor
    · rintro ⟨k,_,w,b⟩
      rwa [uniqueRow v w]
    exact fun y => ⟨n,small,v,y⟩
  rw [pin,propext eq]
  cases bit n <;> simp [Shows,lowFor,sink]

theorem between (c : t ≤ 294 ∨ t=330 ∨ 547 ≤ t) (pin : (h.state t).pins = {}) :
    Shows (h.state t).pins (veto bit t) False := by
  have no : ¬veto bit t := by
    rintro ⟨j,m,y,_⟩
    unfold window During at y
    omega
  rw [pin]
  simp [Shows,no]

theorem pair (small : k < 6) (odd : k%2 = 1)
    (c : Cycle h (pack bit k) (295+36*k))
    (tail : (h.state (295+36*k+71)).pins = sink (lowFor (bit k)))
    (lo : 295+36*k ≤ t) (hi : t < 295+36*k+72) :
    Shows (h.state t).pins (veto bit t) False := by
  by_cases e : t < 295+36*k+36
  · apply vetoed (n:=k) (by omega)
    · unfold window During
      omega
    exact c.1 t lo e
  by_cases end0 : t = 295+36*k+71
  · apply vetoed (n:=k) (by omega)
    · unfold window During
      omega
    rwa [end0]
  apply vetoed (n:=k+1) small
  · unfold window During
    omega
  exact c.2 t (by change 295+36*k+36 ≤ t; omega) (by change t < 295+36*k+71; omega)

theorem roster (s : Loaded h (rosterCode bit) 1) : Sends h (veto bit) never := by
  obtain ⟨b,d⟩ := begin s.accepted s.idle
  have f : Series h (head bit) 0 92 1 :=
    stream b (s.atRow (i:=0) rfl) (by decide) rfl rfl rfl
  have firstCut : Cut (h.state 330) 1 0 := f.tail
  obtain ⟨x,r1,y⟩ := emit (r:=pack bit 1) firstCut (s.atRow (i:=1) rfl) rfl rfl rfl
  change Cut (h.state 402) 2 0 at r1
  obtain ⟨a1,r2,a2⟩ := emit (r:=pack bit 3) r1 (s.atRow (i:=2) rfl) rfl rfl rfl
  change Cut (h.state 474) 3 0 at r2
  obtain ⟨b1,r3,b2⟩ := emit (r:=pack bit 5) r2 (s.atRow (i:=3) rfl) rfl rfl rfl
  change Cut (h.state 546) 4 0 at r3
  have done : Done h 546 := CellRun.finish s.toLaunch (j:=4) (by decide : 90 ≤ 546)
    r3.1 (s.atRow (i:=4) rfl)
  refine ⟨?_,546,by decide,done⟩
  intro t
  have first := f.cycles 0 (by decide)
  rcases (by omega : t≤90 ∨ t=91 ∨ (92≤t ∧ t<295) ∨ (295≤t ∧ t<330) ∨ t=330 ∨
    (331≤t ∧ t<403) ∨ (403≤t ∧ t<475) ∨ (475≤t ∧ t<547) ∨ 547≤t)
    with e|e|e|e|e|e|e|e|e
  · exact between (by omega) (s.before t e)
  · exact between (by omega) (by rw [e]; exact d)
  · exact between (by omega) (first.1 t e.1 e.2)
  · exact vetoed (n:=0) (by decide) (Or.inl e) (first.2 t e.1 e.2)
  · exact between (by omega) (by rw [e]; exact f.last)
  · exact pair (k:=1) (by decide) (by decide) x y e.1 e.2
  · exact pair (k:=3) (by decide) (by decide) a1 a2 e.1 e.2
  · exact pair (k:=5) (by decide) (by decide) b1 b2 e.1 e.2
  exact between (by omega) (done.after t e)

end Machine

end Pinwheel.Collective.Flow.Quiet
