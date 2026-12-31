import Pinwheel.Collective.CadenceOffset
import Pinwheel.Collective.AddressExport

/-! The reference falling pin times an RX of a conjunction of delayed checks. -/
namespace Pinwheel.Collective.Cadence

open Classical Program.StreamingReady Pipeline Skew
open Allocation (quietPin)
open Address (CaptureAt RequestAt ReadBack)
open Strobe (Chip)

variable {a f t i j x y k m n q δ b : Nat} {p : Program} {h : Execution a p}
variable {p' : Program} {out : Execution a p'} {lag : Lag} {data clock : Line}
variable {goal : Prop}

def Stable (h : Execution a p) (f x : Nat) :=
  p.idle.enabled[1] = true ∧ ∀ i, f ≤ i → i < x+2 → (h.input i).command ≠ 3

def Sample (h : Execution a p) (f x : Nat) (goal : Prop) :=
  ∃ i, x+1 ≤ i ∧ i ≤ x+2 ∧ CaptureAt false h f i (decide goal) ∧ ReadBack h i (decide goal)

theorem sensed (pin : Edge h f y) (stay : Stable h f x) (early : f ≤ y)
    (lag : Lag) (lo : f+1 ≤ i) (hi : i ≤ x+2) : quietPin h 1 lag i ↔ lag.tick i ≤ y := by
  have := lag.prior i
  have := lag.now i
  change (¬ Histogram.marker h (lag.tick i) = true) ↔ _
  rw [pin.signal stay.1 (fun j a b => stay.2 j (by omega) (by omega)) (by omega),Nat.not_lt]

theorem arrow (pin : Edge h f x) (stay : Stable h f x)
    (lag : Lag) (lead : f+1 ≤ t) (early : t ≤ x+1) :
    ∃ i, x+1 ≤ i ∧ i ≤ x+2 ∧ ¬quietPin h 1 lag i ∧
      ∀ j, t ≤ j → j < i → quietPin h 1 lag j := by
  have ok : ∀ j, t ≤ j → j ≤ x → quietPin h 1 lag j := by
    intro j a b
    rw [sensed pin stay (by omega) lag (by omega) (by omega)]
    exact Nat.le_trans (lag.now j) b
  by_cases high : quietPin h 1 lag (x+1)
  · refine ⟨x+2,by omega,Nat.le_refl _,?_,?_⟩
    · rw [sensed pin stay (by omega) lag (by omega) (by omega)]
      have := lag.prior (x+2)
      omega
    intro j a b
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with eq|lt
    · exact eq ▸ high
    exact ok j a (by omega)
  exact ⟨x+1,Nat.le_refl _,by omega,high,fun j a b => ok j a (by omega)⟩

theorem judge (pin : Edge h f y) (stay : Stable h f x) (early : f ≤ y)
    (yes : goal → x+2 ≤ y) (no : ¬goal → y+2 ≤ x)
    (lag : Lag) (lo : f ≤ x) (a : x+1 ≤ i) (b : i ≤ x+2) :
    quietPin h 1 lag i ↔ goal := by
  rw [sensed pin stay early lag (by omega) b]
  have := lag.prior i
  have := lag.now i
  by_cases g : goal
  · exact iff_of_true (by have := yes g; omega) g
  exact iff_of_false (by have := no g; omega) g

theorem lowMatch : ∀ a b, (Address.trigger false).guard.matches (Feedback.PairClock.pack a b) = !b := by
  decide +kernel

theorem receive (go : RequestAt false out t) (link : Team.Linked out data clock (t+2))
    (time : t+2 ≤ x+1) (armed : ∃ i, x+1 ≤ i ∧ i ≤ x+2 ∧ ¬clock i ∧
      ∀ j, t+2 ≤ j → j < i → clock j)
    (test : ∀ i, x+1 ≤ i → i ≤ x+2 → (data i ↔ goal)) :
    Sample out t x goal := by
  obtain ⟨i,a,b,now,before⟩ := armed
  have first : Match out (Address.trigger false).guard (t+2) i := by
    refine ⟨by omega,?_,?_⟩
    · rw [link _ (by omega),lowMatch,decide_eq_false now]
      rfl
    intro j lo hi
    rw [link _ (by omega),lowMatch,decide_eq_true (before j lo hi)]
    rfl
  have bit := Address.record go first
  rw [link i (by omega),(Address.pack _ _).2] at bit
  have eq : decide (data i) = decide goal := by simp [test i a b]
  rw [eq] at bit
  exact ⟨i,a,b,bit,Address.report go bit⟩

end Pinwheel.Collective.Cadence
