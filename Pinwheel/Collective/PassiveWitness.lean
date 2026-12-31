import Pinwheel.Collective.PassiveDirect

/-! A certificate that at most k teams can work. Each other team
must have an empty role. Witnesses are visible on one passive line. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
open Options (hits)
open Pooling (bit)
variable {z : Panel p q} {u : Trial p q} {f : Panel p q → A}
variable {w : Switches p} {c : Pattern p q} {s r : Nat → Prop}
variable {a' : Nat} {out : Nat → A} {ts : Rules p q A}

abbrev Choice (p q : Nat) := Fin p → Fin (q+1)

def misses (x : Choice p q) : Pattern p q :=
  fun i => ⟨fun _ _ => False,fun j _ => x i = j.succ⟩

def unmarked (x : Choice p q) (m : Nat) := ∃ h : m < p, x ⟨m,h⟩ = 0

noncomputable def price (x : Choice p q) := hits (unmarked x) p

variable {x y : Choice p q}

theorem plans.iff (z : Panel p q) (i : Fin p) :
    plans z i.val ↔ ∀ j, ∃ b, z i j b := by
  constructor
  · exact fun h j => (roster.filled _ i j).mp (h _ j.isLt)
  exact fun h j lt => (roster.filled _ i ⟨j,lt⟩).mpr (h _)

theorem misses.free (go : land (misses x) z) (on : plans z i.val) :
    x i = 0 := by
  have no (j : Fin q) (eq : x i = j.succ) : False := by
    obtain ⟨b,yes⟩ := (plans.iff _ _).mp on j
    exact (go i j b).2 eq yes
  generalize eq : x i = a
  cases a using Fin.cases
  · rfl
  exact False.elim (no _ eq)

theorem hits_le (f : ∀ i, i < n → s i → r i) : hits s n ≤ hits r n := by
  induction n
  · exact Nat.le_refl _
  rename_i n ih
  rw [hits,hits]
  exact Nat.add_le_add (ih fun i lt => f i (by omega))
    (Pooling.bit.le.mpr (f n (Nat.lt_succ_self _)))

theorem misses.bound (go : land (misses x) z) : count z ≤ price x := by
  apply hits_le
  intro i lt on
  exact ⟨lt,misses.free (i := ⟨i,lt⟩) go on⟩

theorem misses.exists (z : Panel p q) :
    ∃ x, land (misses x) z ∧ price x = count z := by
  have available (i : Fin p) : ∃ k : Fin (q+1),
      (k = 0 ↔ plans z i.val) ∧ ∀ j b, k = j.succ → ¬z i j b := by
    by_cases yes : plans z i.val
    · exact ⟨0,iff_of_true rfl yes,fun j b eq => False.elim (Fin.succ_ne_zero j eq.symm)⟩
    obtain ⟨j,missing⟩ := not_forall.mp (mt (plans.iff z i).mpr yes)
    refine ⟨j.succ,iff_of_false (Fin.succ_ne_zero j) yes,?_⟩
    intro l b eq
    have same : j = l := Fin.succ_inj.mp eq
    subst l
    exact fun on => missing ⟨b,on⟩
  obtain ⟨x,h⟩ := axiomOfChoice available
  refine ⟨x,fun i j b => ⟨False.elim,(h i).2 j b⟩,?_⟩
  apply same
  intro m lt
  exact ⟨fun ⟨_,eq⟩ => (h ⟨m,lt⟩).1.mp eq,fun yes => ⟨lt,(h ⟨m,lt⟩).1.mpr yes⟩⟩

end Pinwheel.Collective.Passive
