import Pinwheel.Collective.StagesDivisors
import Pinwheel.Collective.StagesDates
import Pinwheel.Collective.SampleLineComplete

/-! The scheduling answer is excess time beyond the guard's nominal budget. -/
namespace Pinwheel.Collective.Stages

open Tally SampleLine Program.StreamingReady Pipeline
open Strobe (Chip)
open Cycle (hits act Profile)
open Feedback.Drain (Fell)

variable {a f t n i j k m δ : Nat} {p : Program} {h : Execution a p}
variable {u w : List Bool} {I : Type} {party : I → Chip a} {lags : I → Nat}
variable {locals : I → List Bool} {r : Fin 256}
variable {ws : List (List Bool)} {b : Bool}

def read (t k n c : Nat) := (c-(t+4*(k*n)))/4

theorem endDate (pos : 0 < k) (duration : w.length ≤ k*n) (t : Nat) :
    Meter.date t 4 k n w = t+4*(k*n)+4*served k 0 w := by
  have := balance pos w
  have cap := Nat.mul_le_mul_left k (room pos duration)
  rw [Meter.date,Nat.mul_sub]
  omega

theorem observe (bank : Ballot party locals lags f t w)
    (link : Line party h f) (cfg : Meter.Start (guard r) h f n) (rate : (guard r).stride = 4*k)
    (pos : 0 < k) (load : 0 < n) (duration : w.length ≤ k*n) :
    ∃ c, Fell h c ∧ t+4*(k*n)+4*served k 0 w ≤ c ∧
      c ≤ t+4*(k*n)+4*served k 0 w+1 ∧
      read t k n c = served k 0 w ∧ (∀ i, Can w k 0 i ↔ i ≤ read t k n c) := by
  obtain ⟨δ,le,hc,_⟩ := bank.complete link cfg rate pos load duration
  rw [endDate pos duration] at hc
  refine ⟨_,hc,Nat.le_add_right _ _,?_,?_,?_⟩
  · omega
  · unfold read
    omega
  intro i
  rw [maximum pos]
  unfold read
  omega

theorem scheduling {p' : Program} {h' : Execution a p'} {r' : Fin 256}
    (grid : Uniform k ws) (pos : 0 < k) (rows : 0 < ws.length)
    (bank : Ballot party locals lags f t (wire b ws))
    (one : Line party h f) (two : Line party h' f)
    (fastCfg : Meter.Start (guard r) h f (wire b ws).length) (speed : (guard r).stride = 4)
    (slowCfg : Meter.Start (guard r') h' f ws.length) (rate : (guard r').stride = 4*width b k) :
    ∃ x y, Fell h x ∧ Fell h' y ∧
      (x-(t+4*(wire b ws).length))/4 = available ws ∧
      min k ((y-(t+4*(wire b ws).length))/4) = run ws 0 ∧
      (∀ i, Fits ws 0 i ↔ i ≤ min k ((y-(t+4*(wire b ws).length))/4)) ∧
      (b = true → y ≤ t+4*(wire b ws).length+4*k+1) := by
  have d : 0 < width b k := Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
  have sz := grid.length b
  have len : 0 < (wire b ws).length := sz.symm ▸ Nat.mul_pos d rows
  obtain ⟨x,hx,_,_,readX,_⟩ := observe bank one fastCfg speed (by decide : 0 < 1) len (by simp)
  obtain ⟨y,hy,_,deadline,readY,_⟩ := observe bank two slowCfg rate d rows (Nat.le_of_eq sz)
  rw [single,total,read,Nat.one_mul] at readX
  rw [← equalLength d sz,read,← sz] at readY
  refine ⟨x,y,hx,hy,readX,?_,?_,?_⟩
  · rw [readY,grid.score b (Nat.zero_le _)]
  · intro i
    rw [readY,grid.score b (Nat.zero_le _),grid.optimal (Nat.zero_le _) (Nat.zero_le _)]
  rintro rfl
  have := (grid.range (Nat.zero_le _)).2
  rw [← equalLength d sz,← sz,grid.padded (Nat.zero_le _)] at deadline
  omega

end Pinwheel.Collective.Stages
