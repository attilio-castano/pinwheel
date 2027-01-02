import Pinwheel.Collective.FlowDateWire
import Pinwheel.Collective.RankClock

/-! The whole of the pulse cell can be used, including its two fetch boundaries. -/
namespace Pinwheel.Collective.Flow.Signal

open Program.StreamingReady Pipeline
open Rank (Fetch Rest)

variable {a t s i j b n u f : Nat} {p : Program} {h : Execution a p}
  {r : Fin 256} {z : BitVec 3}

def active (z : BitVec 3) : Pins := {enabled := z}

def emit (z : BitVec 3) (r : Fin 256) : Instruction :=
  .pulse {lowPins := active z, highPins := active z, highDuration := r}

def High (x : State a) (z : BitVec 3) (r : Fin 256) (n : Nat) :=
  x.current = emit z r ∧ x.phase = .high ∧ x.pc = 1 ∧
  x.countdown.toNat = n ∧ x.pins = active z

def Drives (h : Execution a p) (z : BitVec 3) (s t : Nat) :=
  ∀ i, s ≤ i → i < t → (h.state i).pins = active z

theorem load (f : Fetch (h.state t) 1) (row : p.fetch 1 = some (emit z r)) :
    High (h.state (t+3)) z r r.val ∧ Drives h z (t+1) (t+3) := by
  obtain ⟨ph,c⟩ := f
  have y : (h.state t).pc = 1 := BitVec.eq_of_toNat_eq c
  have e : (h.state (t+1)).phase = .boundary ∧ (h.state (t+1)).pc = 1 ∧
      (h.state (t+1)).current = emit z r ∧ (h.state (t+1)).pins = active z := by
    rw [ticking h (by simp [ph,Phase.busy])]
    simp [clock,engine,ph,y,row,emit]
  have m : (h.state (t+2)).phase = .low ∧ (h.state (t+2)).pc = 1 ∧
      (h.state (t+2)).current = emit z r ∧ (h.state (t+2)).countdown = 0 ∧
      (h.state (t+2)).pins = active z := by
    rw [show t+2=t+1+1 by omega,ticking h (by simp [e.1,Phase.busy])]
    simp [clock,engine,e.1,e.2.1,e.2.2.1,emit,State.canReserve,Instruction.isStream,Instruction.cell]
  constructor
  · rw [show t+3=t+2+1 by omega,ticking h (by simp [m.1,Phase.busy])]
    simp [High,clock,engine,m.1,m.2.1,m.2.2.1,m.2.2.2.1,emit,State.enterHigh,State.highPins,
    State.captureData,Instruction.hasHighGuard,Instruction.isStream,Instruction.cell]
  intro i lo hi
  rcases (by omega : i=t+1 ∨ i=t+2) with a|a
  · rw [a,e.2.2.2]
  rw [a,m.2.2.2.2]

theorem High.hold (w : High (h.state t) z r (n+1)) :
    High (h.state (t+1)) z r n := by
  obtain ⟨op,ph,pc,ct,pin⟩ := w
  have v : (h.state t).countdown ≠ 0#8 := by intro e; simp [e] at ct
  have y := BitVec.toNat_sub_of_le (x := (h.state t).countdown) (y := 1#8)
    (by change 1 ≤ (h.state t).countdown.toNat; omega)
  rw [ticking h (by simp [ph,Phase.busy])]
  simp [High,clock,engine,ph,op,pc,v,y,ct,pin]

theorem High.finish (w : High (h.state t) z r n) :
    Fetch (h.state (t+n+1)) 2 ∧ Drives h z t (t+n+2) := by
  induction n generalizing t
  · obtain ⟨op,ph,pc,ct,pin⟩ := w
    have v : (h.state t).countdown = 0 := BitVec.eq_of_toNat_eq ct
    have f : Fetch (h.state (t+1)) 2 ∧ (h.state (t+1)).pins = active z := by
      rw [ticking h (by simp [ph,Phase.busy])]
      simp [Fetch,clock,engine,ph,v,op,pc,emit,State.lastCell,Instruction.isStream,Instruction.cell,
      Program.Streaming.Cell.basePins]
    refine ⟨f.1,?_⟩
    intro i lo hi
    rcases (by omega : i=t ∨ i=t+1) with a|a
    · rw [a,pin]
    rw [a,f.2]
  rename_i n ih
  rw [show t+n.succ=t+1+n by omega]
  obtain ⟨a,b⟩ := ih w.hold
  refine ⟨a,?_⟩
  intro i lo hi
  rcases Nat.eq_or_lt_of_le lo with rfl|e
  · exact w.2.2.2.2
  exact b _ e hi

theorem signal (cut : Fetch (h.state t) 1) (row : p.fetch 1 = some (emit z r))
    (halt : p.fetch 2 = some .halt) (idle : p.idle = {}) :
    Drives h z (t+1) (t+1+(r.val+4)) ∧
    (h.state (t+(r.val+4))).phase.busy ∧ Rest (h.state (t+1+(r.val+4))) := by
  obtain ⟨now,e⟩ := load cut row
  obtain ⟨last,y⟩ := now.finish
  rw [show t+1+(r.val+4)=t+3+r.val+2 by omega,show t+(r.val+4)=t+3+r.val+1 by omega]
  refine ⟨?_,by rw [last.1]; rfl,Rank.halt last halt idle⟩
  intro i lo hi
  by_cases b : i < t+3
  · exact e _ lo b
  exact y _ (by omega) hi

theorem silent (r : Rest (h.state t)) (idle : p.idle = {})
    (no : ∀ j ≥ t, (h.input j).command ≠ 3) (lo : t ≤ i) : (h.state i).pins = {} := by
  have u := (Rank.parked r idle no (i-t)).2
  rwa [Nat.add_sub_of_le lo] at u

end Pinwheel.Collective.Flow.Signal
