import Pinwheel.Collective.DeadlineWinner

/-! A shared active-low marker picks the first clock despite independent one-tick return skew. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}
open Program.StreamingReady Pipeline Cycle Cadence SampleLine
open Strobe (Chip)
variable {I : Type} {a f δ : Nat} {p : Program} {h : Execution a p}
  {party : I → Chip a} {lags : I → Nat} {locals : I → List Bool}
  {low high : Fin 256}
open Skew
open Allocation (quietPin)
variable {ys : Nat → Nat}
variable {c : Nat → Chip a} {tap : Nat → Lag}

def line (c : Nat → Chip a) (tap : Nat → Lag) (m : Nat) : Line :=
  fun u => ∀ j, j ≤ m → quietPin (c j).run 1 (tap j) u

def Stream (c : Nat → Chip a) (ys : Nat → Nat) (t m X : Nat) :=
  ∀ j, j ≤ m → t+2 ≤ ys j ∧ Edge (c j).run (t+2) (ys j) ∧ Stable (c j).run (t+2) X

theorem strike (clocks : Stream c ys t m x) (top : Earliest ys m i)
    (date : ys i ≤ x) (tap : Nat → Lag) :
    ∃ u, ys i+1 ≤ u ∧ u ≤ ys i+2 ∧ ¬line c tap m u ∧
      ∀ j, t+1+2 ≤ j → j < u → line c tap m j := by
  have high : ∀ j, t+1+2 ≤ j → j ≤ ys i → line c tap m j := by
    intro j lo hi k hk
    obtain ⟨a,b,d⟩ := clocks k hk
    rw [sensed b d a _ (by omega) (by omega)]
    exact Nat.le_trans ((tap k).now j) (Nat.le_trans hi (top.2 k hk))
  obtain ⟨a,b,d⟩ := clocks i top.1
  have low : ¬line c tap m (ys i+2) := by
    intro quiet
    have left := quiet i top.1
    rw [sensed b d a _ (by omega) (by omega)] at left
    have := (tap i).prior (ys i+2)
    omega
  by_cases up : line c tap m (ys i+1)
  · refine ⟨ys i+2,by omega,by omega,low,?_⟩
    intro j lo hi
    by_cases le : j ≤ ys i
    · exact high _ lo le
    rwa [show j=ys i+1 by omega]
  exact ⟨ys i+1,by omega,by omega,up,fun j lo hi => high j lo (by omega)⟩

end Pinwheel.Collective.Deadline
