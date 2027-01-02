import Pinwheel.Collective.ConceptChain

/-! One-hop propagation on disjoint directed cycles.
Only the visible bits have a prescribed final value. A hidden bit
may start at either level, independent of the initial visible set. -/
namespace Pinwheel.Collective.Rotation

open Concept Classical

variable {V M G : Type} {h j k n s b : Nat}

abbrev History (V M : Type) := Nat → Subset V → Subset (V ⊕ M)

def one (v : V) : Subset V := fun u => v = u

def start (pad : Subset M) (x : Subset V) : Subset (V ⊕ M)
  | .inl v => x v
  | .inr b => pad b

def target (a : V → V) (x : Subset V) (v : V) := x v ∨ ∃ u, x u ∧ a u = v

structure Cycles (a : V → V) : Prop where
  inj : Function.Injective a
  move : ∀ v, a v ≠ v
  two : ∀ v, a (a v) ≠ v

structure Solves (a : V → V) (u : History V M) (h : Nat) : Prop where
  begin : ∃ pad, u 0 = start pad
  act : ∀ j, j < h → Coherent (u j) (u (j+1))
  done : ∀ x v, u h x (.inl v) ↔ target a x v

variable {a : V → V} {u : History V M} {x y : Subset V} {v w : V}

theorem Solves.advance (p : Solves a u h) (le : j ≤ k) (bound : k ≤ h) :
    below (u j x) (u k x) := by
  induction le
  · exact below.rfl _
  rename_i k _ ih; exact (ih (by omega)).trans ((p.act _ bound).1 _)

theorem Solves.later (p : Solves a u h) (le : j ≤ k) (bound : k ≤ h)
    (sub : below (u j x) (u j y)) : below (u k x) (u k y) := by
  induction le
  · exact sub
  rename_i k _ ih; have ok := p.act k bound
  exact ok.2 x y ((ih (by omega)).trans (ok.1 y))

theorem Solves.mono (p : Solves a u h) (le : j ≤ h) (sub : below x y) :
    below (u j x) (u j y) := by
  apply p.later (Nat.zero_le j) le
  obtain ⟨pad,eq⟩ := p.begin; rw [eq]
  rintro (v|m); exact sub v; exact id

theorem Solves.keeps (p : Solves a u h) (le : j ≤ h) (on : x v) : u j x (.inl v) := by
  apply p.advance (Nat.zero_le _) le
  obtain ⟨pad,eq⟩ := p.begin; rw [eq]; exact on

theorem Solves.limit (p : Solves a u h) (le : j ≤ h) (on : u j (one v) (.inl w)) :
    v = w ∨ a v = w := by
  have atEnd := (p.done _ _).mp (p.advance le (Nat.le_refl _) _ on)
  simpa [target,one] using atEnd

theorem Solves.travel (p : Solves a u h) (v : V) : u h (one v) (.inl (a v)) := by
  exact (p.done _ _).mpr (Or.inr ⟨v,rfl,rfl⟩)

theorem Cycles.noLeak (g : Cycles a) (p : Solves a u h) (le : j ≤ h) :
    ¬below (u j (one (a v))) (u j (one v)) := by
  intro sub
  have slip := p.later le (Nat.le_refl _) sub _ (p.travel (a v))
  exact (p.limit (Nat.le_refl _) slip).elim (fun eq => g.two v eq.symm) (fun eq => g.move (a v) eq.symm)

theorem Cycles.first (g : Cycles a) (p : Solves a u h) (le : 1 ≤ h) :
    ¬u 1 (one v) (.inl (a v)) := by
  intro on; apply g.noLeak (v := v) p le
  have ok := p.act 0 le; apply ok.2
  have same := ok.1 (one v); obtain ⟨pad,eq⟩ := p.begin; rw [eq] at same ⊢
  rintro (w|m) mem
  · change a v = w at mem; exact mem ▸ on
  exact same (.inr m) mem

end Pinwheel.Collective.Rotation
