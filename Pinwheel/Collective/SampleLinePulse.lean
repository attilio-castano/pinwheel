import Pinwheel.Collective.TallyLine
import Pinwheel.Collective.MeterReport

/-! Arbitrary zero- or one-clock sender delay. No logical slot moves to another block. -/
namespace Pinwheel.Collective.SampleLine

open Tally Program.StreamingReady Pipeline
open Strobe (Chip)
open Cycle (hits act Profile)
open Feedback.Drain (Fell)

variable {a f t n i j k m δ : Nat} {p : Program} {h : Execution a p}
variable {u w : List Bool} {I : Type} {party : I → Chip a} {lags : I → Nat}
variable {locals : I → List Bool} {r : Fin 256}

def pulse (δ i : Nat) := decide (δ ≤ i ∧ i < δ+3)

theorem aligned (q : Send h f t u) (hj : j < u.length) (hi : i < 4) :
    (h.state (t+4*j+i)).pins = drive (u[j] && decide (i < 3)) := by
  have narrow : 4*j+i < (emit u).length := by rw [emitWidth]; omega
  have eq := emitGet u hj hi
  rw [List.getElem?_eq_getElem narrow,Option.some.injEq] at eq
  rw [Nat.add_assoc,q.during narrow,eq]

theorem delayed (q : Send h f (t+δ) u) (lead : f+3 ≤ t) (lag : δ ≤ 1)
    (hj : j < u.length) (hi : i < 4) :
    (h.state (t+4*j+i)).pins = drive (u[j] && pulse δ i) := by
  by_cases seen : δ ≤ i
  · rw [show t+4*j+i = t+δ+4*j+(i-δ) by omega,aligned q hj (by omega)]
    simp [pulse,seen,show (i-δ < 3) = (i < δ+3) by apply propext; omega]
  have a : δ = 1 := by omega
  have b : i = 0 := by omega
  subst δ i
  cases j
  · rw [q.before (by omega) (by omega)]
    simp [pulse]
  rename_i j
  rw [show t+4*(j+1)+0 = t+1+4*j+3 by omega,aligned q (by omega) (by decide)]
  simp [pulse]

theorem exactEmit (w : List Bool) : Blocks.Packed 4 0 (emit w) w := by
  induction w
  · exact .nil
  rename_i b w ih
  exact .cons (u := [b,b,b,false]) (v := emit w) (by cases b <;> exact ⟨by decide,rfl,rfl⟩) ih

theorem sameFee (k : Nat) (pos : 0 < k) (w : List Bool) :
    hits (4*k) 0 (emit w) = hits k 0 w ∧
    act (4*k) (emit w) 0 = 4*act k w 0 := by
  obtain ⟨eq,r,bound,phase⟩ := (exactEmit w).lift pos 0 (Nat.zero_le _)
  refine ⟨eq,?_⟩
  simpa [Nat.eq_zero_of_le_zero bound] using phase

end Pinwheel.Collective.SampleLine
