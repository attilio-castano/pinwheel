import Pinwheel.Collective.SkewLinks

/-! At every slow port, the raw sample for j is inside
the common data interval of row j itself. This includes
the opener whose first read is before the fast reservation. -/
namespace Pinwheel.Collective.Skew

open Classical Strobe Pooling
open Alternate (Tap Layer outward inward population Served Source released okAt askAt)
variable {bus n k t i j r d : Nat} {U : Type}
variable {sheets : U → Sheet n k 2} {lanes : U → Fin k → Fin 2 → Source bus}
variable {mode : Fin k → Duty} {lag : U → Lag}
variable {b : Fin k} {a : Fin 2} {u : U}
variable {outer : Tap k 2 → Chip bus} {inner : Fin k → Chip bus}
variable {seed : Fin k → Prop}

open Alternate (replies returned Closed)
variable {l : Links U k} {pop : Fin k → Nat} {delay : Fin k → U → Lag} {row : Fin n}

structure Station (lanes : U → Fin k → Fin 2 → Source bus) (mode : Fin k → Duty) (u : U)
    (delay : Fin k → U → Lag) (pop : Fin k → Nat) (t n : Nat) : Prop where
  closed : ∀ b, Closed (lanes u b 1) (t+(mode b).start+12*(n+1)) (pop b)
  inputs : ∀ b i, t ≤ i → (((lanes u b 1).chip.run.input i).rawInputs[0] ↔ net lanes (delay b) b 1 i)

def plan (bits : Fin k → List Bool) (j : Nat) (b : Fin k) : Fin 2 :=
  if (bits b)[j]?.getD false then 1 else 0

theorem Station.vote (station : Station lanes mode u delay pop t n)
    (go : Codes sheets lanes mode t) (row : Fin n) (b : Fin k) :
    returned (lanes u b 1) (pop b) row.val ↔ allow (Options.mergeAll (population sheets)) row b 1 := by
  have rx : (mode b).cell.receive := by cases mode b <;> rfl
  rw [Served.sample (go.slow u b) (mode b).size rx (station.closed b)
    (Nat.lt_succ_of_lt row.isLt),Alternate.inputBit]
  simp only [show (mode b).cell.rxInput.val = 0 by cases mode b <;> rfl]
  have := (mode b).bounds
  rw [station.inputs b _ (by omega),net,Options.mergeAll.allow,Alternate.owners]
  apply forall_congr'
  intro x
  have le := Nat.le_of_lt row.isLt
  rw [(go.slow x b).held le (by omega) (by omega),go.other x b _ le]
  simp [okAt,row.isLt]

theorem Station.pick (station : Station lanes mode u delay pop t n)
    (go : Codes sheets lanes mode t) (row : Fin n) (b : Fin k) :
    plan (replies lanes u pop) row.val b = Options.choose (population sheets) row b := by
  have agree : Read (Options.send (fun _ _ => 0)) (population sheets) (row,b,1) 1 ↔
      allow (Options.mergeAll (population sheets)) row b 1 := Options.send.early (fun _ _ => 0)
  have eq := (station.vote go row b).trans agree.symm
  unfold plan Options.choose
  by_cases yes : returned (lanes u b 1) (pop b) row.val
  · rw [if_pos (eq.mp yes)]
    exact if_pos yes
  rw [if_neg (mt eq.mpr yes)]
  exact if_neg yes

theorem Station.valid (station : Station lanes mode u delay pop t n)
    (go : Codes sheets lanes mode t) (best : Options.First (Options.mergeAll (population sheets)) r) :
    Alternate.Solves sheets r (plan (replies lanes u pop) r) := by
  refine ⟨best,?_⟩
  intro fit b
  by_cases waiver : ∃ x, ¬need (sheets x) ⟨r,fit⟩ b
  · exact Or.inl waiver
  right
  have all := not_exists.mp waiver
  have demand : ∀ s, population sheets s → need s ⟨r,fit⟩ b :=
    (Alternate.owners _).mpr (fun x => Classical.byContradiction (all x))
  rw [station.pick go ⟨r,fit⟩ b]
  exact (Alternate.owners _).mp (Options.choose.valid (best.hit fit) demand)

end Pinwheel.Collective.Skew
