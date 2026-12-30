import Pinwheel.Collective.OrdinalMonitor
import Pinwheel.Collective.QuotaExact

/-! Combine a listener timestamp with any owner's RX replies.
Compare the unfiltered decision with the two-table quota query. -/
namespace Pinwheel.Collective.Ordinal

open Classical Skew Strobe Pooling
open Alternate (Layer Path outward inward population Source)
variable {bus n k i j t q : Nat} {U : Type}
variable {p : Sheet n k 2 → Prop} {seed : Fin k → Prop} {enable : Nat → Prop}
open Feedback.PairClock (pack)
variable {outer : Port k → Chip bus} {inner : Fin k → Chip bus}
variable {sheets : U → Sheet n k 2} {lanes : U → Fin k → Fin 2 → Source bus}
variable {mode : Fin k → Duty}
variable {l : Layout U k} {obs : Chip bus}
variable {x y : Line} {pin : Fin k → Fin 3} {lag : Fin k → Lag}
open Alternate (replies)
variable {u : U} {pop : Fin k → Nat} {delay : Fin k → U → Lag}

def Implements (sheets : U → Sheet n k 2) (j : Nat) (a : Fin k → Fin 2) :=
  ∀ h : j < n, ∀ b, (∃ u, ¬need (sheets u) ⟨j,h⟩ b) ∨ ∀ u, allow (sheets u) ⟨j,h⟩ b (a b)

theorem assignment (go : Codes sheets lanes mode t)
    (station : Station lanes mode u delay pop t n)
    (seen : Observed obs.run (t+5+12) n q (qualifies (population sheets) enable) i)
    (yes : read (t+5+12) n q i = some (.row j)) :
    Found (qualifies (population sheets) enable) n q j ∧
      Implements sheets j (plan (replies lanes u pop) j) ∧
      ∀ fit : j < n, plan (replies lanes u pop) j =
        Options.choose (population sheets) ⟨j,fit⟩ := by
  obtain ⟨_,_,a,edge,valid⟩ := seen
  rw [yes] at edge
  cases edge
  change Found _ _ _ _ at valid
  refine ⟨valid,?_,fun fit => funext (station.pick go ⟨j,fit⟩)⟩
  intro fit b
  by_cases waiver : ∃ x, ¬need (sheets x) ⟨j,fit⟩ b
  · exact Or.inl waiver
  right
  have demand : ∀ s, population sheets s → need s ⟨j,fit⟩ b :=
    (Alternate.owners _).mpr (fun x => Classical.byContradiction (not_exists.mp waiver x))
  rw [station.pick go ⟨j,fit⟩ b]
  exact (Alternate.owners _).mp (Options.choose.valid (valid.2.1.2 fit) demand)

def owners (a b : Formula.Table n k 2) (side : Bool) : Sheet n k 2 :=
  if side then Options.sheet a else Options.sheet b

theorem sameQuestion (a b : Formula.Table n k 2)
    (seen : Observed obs.run (t+5+12) n q
      (qualifies (population (owners a b)) (fun _ => True)) i) :
    Quota.question n k 2 (Quota.quota n q) a b ↔ i+7 ≤ t+5+12+12*n := by
  rw [seen.2.1,Quota.sameQuota]
  intro row
  have eq : population (owners a b) = Options.pair a b := by
    funext s; simp [population,owners,Options.pair,eq_comm,or_comm]
  simp [eq,qualifies,row.isLt]

theorem Probe.quota {outer : Port k → Chip bus} {lanes : Bool → Fin k → Fin 2 → Source bus}
    {l : Layout Bool k} {a b : Formula.Table n k 2}
    (probe : Probe obs inner pin lag x y t n q) (second : Early bus t n y)
    (board : ArrayRun outer inner lanes l t n) (go : Codes (owners a b) lanes mode t)
    (start : Start outer inner (t+5) n seed) (hot : ∃ b, seed b) (fit : q ≤ n+1)
    (edge : Alternate.Edge obs.run (t+5+12) i) :
    Quota.question n k 2 (Quota.quota n q) a b ↔ i ≤ t+5+12*n+5 := by
  have listener := probe.read (unrestricted second) board go start hot
  have seen := listener.stamp probe.positive fit edge
  rw [sameQuestion a b seen]
  omega

end Pinwheel.Collective.Ordinal
