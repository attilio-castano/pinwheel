import Pinwheel.Collective.ConceptLoop
import Pinwheel.Collective.CrossingCount

/-! When only one flag may change, each minimal trigger must
be acted on by a single step of any successful program. -/
namespace Pinwheel.Collective.Pairs

open Concept Crossing Classical

variable {G : Type} {d h j : Nat}

abbrev Mark (d : Nat) := Fin d × Bool
abbrev Node (d : Nat) := Option (Mark d)

def alert (s : Subset (Node d)) : Subset (Node d)
  | none => s none ∨ ∃ i, ∀ b, s (some (i,b))
  | some x => s (some x)

def pair (i : Fin d) : Subset (Node d) := fun x => ∃ b, x = some (i,b)

def Solves (r : Nat → Context (Node d) G) (h : Nat) :=
  ∀ s, run r s h = alert s

def Safe (r : Context (Node d) G) := ∀ s, below (close r s) (alert s)

def Fires (r : Context (Node d) G) (i : Fin d) := close r (pair i) none

variable {r : Nat → Context (Node d) G} {s : Subset (Node d)}

theorem idempotent (s : Subset (Node d)) : alert (alert s) = alert s := by
  funext x
  cases x <;> simp [alert]

theorem Solves.safe (ok : Solves r h) (lt : j < h) : Safe (r j) := by
  intro s
  have le := run.force r s lt
  rwa [ok] at le

theorem Solves.fires (ok : Solves r h) (i : Fin d) : ∃ j, j < h ∧ Fires (r j) i := by
  apply byContradiction
  intro fail
  have fixed : Common r h (pair i) := by
    intro k lt
    refine below.symmEq ?_ (close.grows _ _)
    rintro (_|x) on
    · exact False.elim (fail ⟨k,lt,on⟩)
    exact ok.safe lt _ _ on
  have unchanged := (common _ _ _).mpr fixed
  rw [ok] at unchanged
  have yes : alert (pair i) none := Or.inr ⟨i,fun b => ⟨b,rfl⟩⟩
  rw [unchanged] at yes
  simp [pair] at yes

theorem solves (safe : ∀ j, j < h → Safe (r j))
    (fires : ∀ i, ∃ j, j < h ∧ Fires (r j) i) : Solves r h := by
  intro s
  apply below.symmEq
  · have same : Common r h (alert s) := by
      intro k lt
      have bound := safe k lt (alert s)
      rw [idempotent] at bound
      exact bound.symmEq (close.grows _ _)
    have up := run.mono r h (show below s (alert s) by rintro (_|x) on; exact Or.inl on; exact on)
    rwa [(common _ _ _).mpr same] at up
  rintro (_|x) on
  · rcases on with lit|⟨i,both⟩
    · exact run.keep _ _ _ _ lit
    obtain ⟨j,lt,yes⟩ := fires i
    have sub : below (pair i) s := by rintro _ ⟨b,rfl⟩; exact both b
    exact run.force _ _ lt _ ((law _).mono sub _ yes)
  exact run.keep _ _ _ _ on

end Pinwheel.Collective.Pairs
