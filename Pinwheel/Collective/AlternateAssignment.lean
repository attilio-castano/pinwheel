import Pinwheel.Collective.AlternateVotes

/-! Two options. The stamped index selects a complete
assignment from the same receivers that supplied the offers. -/
namespace Pinwheel.Collective.Alternate

open Classical Pooling Strobe
open Feedback.Drain (Fell)

variable {bus n k j i t d : Nat} {U : Type}
variable {sheets : U → Sheet n k 2} {lanes : U → Fin k → Fin 2 → Source bus}
variable {b : Fin k}
variable {outer : Tap k 2 → Chip bus} {inner : Fin k → Chip bus}
variable {pin : Tap k 2 → Fin 3} {seed : Fin k → Prop} {r : Nat}
variable {c z : Nat → Prop} {group : Fin k → Nat → Prop}

open Feedback.PairClock (pack)

variable {duty : Fin k → Duty} {pop : Fin k → Nat}
variable {x : U} {row : Fin n}

def plan (bits : Fin k → List Bool) (duty : Fin k → Duty) (j : Nat) (b : Fin k) : Fin 2 :=
  if (bits b)[j+(duty b).shift]?.getD false then 1 else 0

structure Station (lanes : U → Fin k → Fin 2 → Source bus) (x : U)
    (duty : Fin k → Duty) (pop : Fin k → Nat) (t n : Nat) : Prop where
  run : ∀ b, Served (lanes x b 1) (duty b).cell t (n+1)
  read : ∀ b, Takes (lanes x b 1) (signal lanes b 1) t n (pop b)

def replies (lanes : U → Fin k → Fin 2 → Source bus) (x : U) (pop : Fin k → Nat) :=
  fun b => exportAt (lanes x b 1) (pop b)

structure Solves (sheets : U → Sheet n k 2) (j : Nat) (word : Fin k → Fin 2) : Prop where
  first : Options.First (Options.mergeAll (population sheets)) j
  valid : ∀ fit : j < n, ∀ b, (∃ u, ¬need (sheets u) ⟨j,fit⟩ b) ∨
    ∀ u, allow (sheets u) ⟨j,fit⟩ b (word b)

theorem Station.pick (station : Station lanes x duty pop t n)
    (offers : Codes sheets lanes 0 t) (row : Fin n) (b : Fin k) :
    plan (replies lanes x pop) duty row.val b = Options.choose (population sheets) row b := by
  have agree : Read (Options.send (fun _ _ => 0)) (population sheets) (row,b,1) 1 ↔
      allow (Options.mergeAll (population sheets)) row b 1 := Options.send.early (fun _ _ => 0)
  have eq := (offers.votes (row := row) (by decide) (station.run b) (station.read b)).trans agree.symm
  unfold plan Options.choose
  by_cases yes : Alternate.pick (lanes x b 1) (duty b) (pop b) row.val
  · rw [if_pos (eq.mp yes)]
    exact if_pos yes
  rw [if_neg (mt eq.mpr yes)]
  exact if_neg yes

theorem Station.valid (station : Station lanes x duty pop t n)
    (offers : Codes sheets lanes 0 t)
    (best : Options.First (Options.mergeAll (population sheets)) r) :
    Solves sheets r (plan (replies lanes x pop) duty r) := by
  refine ⟨best,?_⟩
  intro fit b
  by_cases waiver : ∃ u, ¬need (sheets u) ⟨r,fit⟩ b
  · exact Or.inl waiver
  right
  have all := not_exists.mp waiver
  have demand : ∀ s, population sheets s → need s ⟨r,fit⟩ b :=
    (owners _).mpr (fun u => Classical.byContradiction (all u))
  rw [station.pick offers ⟨r,fit⟩ b]
  exact (owners _).mp (Options.choose.valid (best.hit fit) demand)

theorem Wiring.assignment (go : Wiring outer inner pin c z group lanes 0 t n)
    (offers : Codes sheets lanes 0 t)
    (begin : Launch outer inner (t+2) n seed) (hot : ∃ b, seed b)
    (station : Station lanes x duty pop t n)
    (obs : Edge (outer (b,none)).run (t+8*n+11) i) :
    Solves sheets (Alternate.stamp t n i)
      (plan (replies lanes x pop) duty (Alternate.stamp t n i)) := by
  letI : Nonempty U := ⟨x⟩
  obtain ⟨r,best⟩ := Options.firstOf (Options.mergeAll (population sheets))
  rw [go.stamp offers begin hot best obs]
  exact station.valid offers best

end Pinwheel.Collective.Alternate
