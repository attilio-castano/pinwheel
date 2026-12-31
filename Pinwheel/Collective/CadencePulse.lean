import Pinwheel.Collective.CadenceMarker

/-! A blank pulse at PC 1 shifts the terminal marker across all 511 available delays. -/
namespace Pinwheel.Collective.Cadence

open Program.StreamingReady Pipeline Cycle Feedback
open Feedback.Drain (Fetch)
open Histogram (marker Silent)

variable {a t i j q lo hi : Nat} {p : Program} {h : Execution a p}
  {l r : Fin 256} {ph : Phase}

def pause (l r : Fin 256) : Instruction := .pulse {lowDuration := l, highDuration := r}

def Hold (s : State a) (l r : Fin 256) (ph : Phase) (q : Nat) :=
  s.pc = 1 ∧ s.current = pause l r ∧ s.phase = ph ∧ s.countdown.toNat = q ∧ s.pins = {}

theorem loadPulse (cut : Fetch (h.state t) 1) (op : p.fetch 1 = some (pause l r)) :
    Hold (h.state (t+2)) l r .low l.val ∧ Silent h t (t+2) := by
  obtain ⟨ph,pc,pin⟩ := cut
  have a : (h.state (t+1)).phase = .boundary ∧ (h.state (t+1)).pc = 1 ∧
      (h.state (t+1)).current = pause l r ∧ (h.state (t+1)).pins = {} := by
    rw [ticking h (by simp [ph,Phase.busy])]
    simp [clock,engine,ph,pc,op,pause]
  constructor
  · rw [show t+2=t+1+1 by omega,ticking h (by simp [a.1,Phase.busy])]
    simp [Hold,clock,engine,a.1,a.2.1,a.2.2.1,pause,State.canReserve,Instruction.isStream,
      Instruction.cell]
  intro i lo hi
  unfold marker
  rcases (by omega : i=t ∨ i=t+1) with eq|eq
  · rw [eq,pin]; rfl
  rw [eq,a.2.2.2]
  rfl

theorem Hold.tick (now : Hold (h.state t) l r ph (q+1)) (which : ph = .low ∨ ph = .high) :
    Hold (h.state (t+1)) l r ph q := by
  obtain ⟨pc,op,stage,timer,out⟩ := now
  have nz : (h.state t).countdown ≠ 0#8 := by intro eq; simp [eq] at timer
  have dec := BitVec.toNat_sub_of_le (x := (h.state t).countdown) (y := 1#8)
    (by change 1 ≤ (h.state t).countdown.toNat; omega)
  rcases which with rfl|rfl <;> rw [ticking h (by simp [stage,Phase.busy])] <;>
    simp [Hold,clock,engine,op,pc,stage,nz,dec,timer,out]

theorem Hold.until (now : Hold (h.state t) l r ph q) (which : ph = .low ∨ ph = .high) :
    Hold (h.state (t+q)) l r ph 0 ∧ Silent h t (t+q+1) := by
  induction q generalizing t
  · refine ⟨now,?_⟩
    intro i lo hi
    rw [marker,show i=t by omega,now.2.2.2.2]
    rfl
  rename_i q ih
  have next := ih (now.tick which)
  rw [show t+q.succ=t+1+q by omega]
  refine ⟨next.1,Silent.join ?_ next.2⟩
  intro i lo hi
  rw [marker,show i=t by omega,now.2.2.2.2]
  rfl

theorem Hold.toHigh (now : Hold (h.state t) l r .low 0) :
    Hold (h.state (t+1)) l r .high r.val := by
  obtain ⟨pc,op,ph,timer,_⟩ := now
  have cd : (h.state t).countdown = 0 := BitVec.eq_of_toNat_eq timer
  rw [ticking h (by simp [ph,Phase.busy])]
  simp [Hold,clock,engine,pc,op,ph,cd,pause,State.enterHigh,State.highPins,State.captureData,
    Instruction.hasHighGuard,Instruction.isStream,Instruction.cell]

theorem Hold.fetch (now : Hold (h.state t) l r .high 0) : Fetch (h.state (t+1)) 2 := by
  obtain ⟨pc,op,ph,timer,_⟩ := now
  have cd : (h.state t).countdown = 0 := BitVec.eq_of_toNat_eq timer
  rw [ticking h (by simp [ph,Phase.busy])]
  simp [Fetch,clock,engine,pc,op,ph,cd,pause,State.lastCell,Instruction.isStream,Instruction.cell,
    Program.Streaming.Cell.basePins]

theorem pulseTail (op : p.fetch 1 = some (pause l r)) (endRow : p.fetch 2 = some .halt) :
    Tail h (l.val + r.val + 4) := by
  intro t cut
  obtain ⟨enter,pre⟩ := loadPulse cut op
  obtain ⟨lo,first⟩ := enter.until (Or.inl rfl)
  obtain ⟨hi,second⟩ := lo.toHigh.until (Or.inr rfl)
  have fetch := hi.fetch
  obtain ⟨fall,rest⟩ := fetch.done (h := h) (t := t+2+l.val+1+r.val+1) endRow
  rw [show t+(l.val+r.val+4) = t+2+l.val+1+r.val+1 by omega]
  refine ⟨fall,Silent.join (pre.join (first.join second)) ?_,rest⟩
  intro i a b
  rw [marker,show i=t+2+l.val+1+r.val+1 by omega,fetch.2.2]
  rfl

theorem pulseExists (low : 4 ≤ q) (high : q ≤ 514) :
    ∃ l r : Fin 256, l.val + r.val + 4 = q := by
  exact ⟨⟨min 255 (q-4),by omega⟩,⟨q-259,by omega⟩,by simp only; omega⟩

end Pinwheel.Collective.Cadence
