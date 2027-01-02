import Pinwheel.Collective.FlowHubToll

/-! An author implements only one step around zero. Correctness and
two prices lift to every table, including when a step uses timed contacts. -/
namespace Pinwheel.Collective.Flow.Hub

open Colors Screen Duplex

variable {n p q : Nat} {C : Type} {issue : C → Action (Fin n)}
  {f : SetOf n → SetOf n} {x : SetOf n} {w : List (Step (SetOf n))}
  {lower : Step (SetOf n) → List C}

local instance codeEq : DecidableEq (SetOf n) := InPlace.equal

def compile (lower : Step (SetOf n) → List C) (f : SetOf n → SetOf n) :=
  (plan nobody (rows n) f).flatMap lower

def Implements (lower : Step (SetOf n) → List C) (issue : C → Action (Fin n)) :=
  ∀ s z, Moves (List.finRange n) (enroll z) ((lower s).map issue) (enroll (act nobody z s))

def Priced (lower : Step (SetOf n) → List C) (p q : Nat) :=
  ∀ s, (lower s).length ≤ if s.merge then q else p

theorem Implements.table (h : Implements lower issue) :
    Moves (List.finRange n) (enroll x) ((compile lower f).map issue) (enroll (f x)) := by
  rw [compile,List.map_flatMap]
  have j : (plan nobody (rows n) f).foldl (act nobody) x = f x :=
    exact_plan (Four.distinct n) enumerate
  rw [←j]
  exact Moves.fold (step:=act nobody) (compile:=fun s => (lower s).map issue) (fun s _ => h s)

theorem Priced.parts (h : Priced lower p q) :
    (w.flatMap lower).length ≤ tariff p q w := by
  induction w
  · simp [tariff]
  rename_i s w ih
  rw [List.flatMap_cons,List.length_append]
  exact Nat.add_le_add (h s) ih

theorem Priced.table (h : Priced lower p q) (r : p ≤ q+q) :
    (compile lower f).length ≤ (p+q)*2^n := by
  rw [compile,←Colors.size n]
  exact Nat.le_trans h.parts (cost r (Four.distinct n) enumerate)

end Pinwheel.Collective.Flow.Hub
