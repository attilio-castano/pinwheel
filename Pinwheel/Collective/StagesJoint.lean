import Pinwheel.Collective.StagesClock

/-! A booking is allowed exactly when all the voters permit that same task and date. -/
namespace Pinwheel.Collective.Stages

open Tally SampleLine Program.StreamingReady Pipeline
open Strobe (Chip)
open Cycle (hits act Profile)
open Feedback.Drain (Fell)

variable {a f t n i j k m δ : Nat} {p : Program} {h : Execution a p}
variable {u w : List Bool} {I : Type} {party : I → Chip a} {lags : I → Nat}
variable {locals : I → List Bool} {r : Fin 256}
variable {ws : List (List Bool)} {b : Bool}

inductive Pooled : List (List Bool) → (I → List (List Bool)) → Prop
  | nil : Pooled [] (fun _ => [])
  | cons {w : List Bool} {v : I → List Bool} {ws : List (List Bool)}
      {cal : I → List (List Bool)} :
      Overlay w v → Pooled ws cal → Pooled (w::ws) (fun m => v m :: cal m)

variable {cal : I → List (List Bool)}

theorem Pooled.votes (h : Pooled ws cal) (nonempty : Nonempty I) (b : Bool) :
    Overlay (wire b ws) (fun m => wire b (cal m)) := by
  have pad : Overlay (if b then [true] else []) (fun _ : I => if b then [true] else []) := by
    cases b
    · exact .nil
    exact .cons (bits := fun _ => true) (by simp) .nil
  induction h
  · exact .nil
  rename_i head _ ih
  exact (head.append pad).append ih

theorem cleared (h : Overlay w locals) (nonempty : Nonempty I) (i : Nat) :
    w[i]? = some false ↔ ∀ m, (locals m)[i]? = some false := by
  induction h generalizing i
  · obtain ⟨m⟩ := nonempty
    simp
    exact ⟨m,trivial⟩
  rename_i t bits _ _ now _ ih
  cases i
  · simp
    grind
  exact ih _

theorem Pooled.permitted (h : Pooled ws cal) (nonempty : Nonempty I) (i j : Nat) :
    Allowed ws i j ↔ ∀ m, Allowed (cal m) i j := by
  induction h generalizing j
  · obtain ⟨m⟩ := nonempty
    simp [Allowed]
    exact ⟨m,trivial⟩
  rename_i head _ ih
  cases j
  · simpa [Allowed] using cleared head nonempty i
  exact ih _

end Pinwheel.Collective.Stages
