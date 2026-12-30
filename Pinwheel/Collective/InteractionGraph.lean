import Pinwheel.Collective.InteractionCut
import Pinwheel.Collective.Trit

/-! Each owner holds a truth table on two coordinates. A coloring
with both colors present at every vertex certifies exact optimality
of the literal program. Parallel edges represent independent owners. -/
namespace Pinwheel.Collective.Interaction.Graph

open Compatibility Compatibility.Pair

abbrev Edges (r v : Nat) := Fin r → Fin v × Fin v

variable {r v n : Nat} {e : Edges r v} {team : Team r} {side : Bool}

def labels (e : Edges r v) (n : Nat) : Labels r ((n+1)^v) (Fin (n+1) × Fin (n+1)) :=
  fun i j => (digits n v j (e i).1, digits n v j (e i).2)

def touches (e : Edges r v) (team : Team r) (side : Bool) : Prop :=
  ∀ j, ∃ i, team i = side ∧ ((e i).1 = j ∨ (e i).2 = j)

instance : Decidable (touches e team side) := by unfold touches; infer_instance

theorem sees (ok : touches e team side) (n : Nat) : Covers (labels e n) team side := by
  intro x y eq
  apply digits_injective n v
  funext j
  obtain ⟨i, hi, edge⟩ := ok j
  have both := Prod.mk.inj (eq i hi)
  rcases edge with rfl | rfl
  · exact both.1
  exact both.2

theorem necessary (ok : Covers (labels e (n+1)) team side) : touches e team side := by
  intro j
  apply Classical.byContradiction
  intro skip
  let f := fun _ : Fin v => (0 : Fin (n+1+1))
  let g := fun t : Fin v => if t = j then (1 : Fin (n+1+1)) else 0
  have eq : rank (n+1) v f = rank (n+1) v g := by
    apply ok
    intro i hi
    have miss : ¬((e i).1 = j ∨ (e i).2 = j) := fun yes => skip ⟨i, hi, yes⟩
    simp [labels, digits_rank, f, g, (not_or.mp miss).1, (not_or.mp miss).2]
  have same := congrArg (digits (n+1) v) eq
  rw [digits_rank, digits_rank] at same
  have diff := congrFun same j
  simp [f, g] at diff

theorem full (first : touches e team true) (second : touches e team false)
    {prog : Program r (Fin (n+1) × Fin (n+1) → Bool)}
    (works : ∀ x, eval prog x = Triangle.odd (join (labels e n) x)) : (n+1)^v ≤ prog.length := by
  exact optimal (sees first _) (sees second _) works

def duplicate : Edges 4 3 :=
  fun i => ([(0,1),(0,1),(1,2),(2,0)] : List (Fin 3 × Fin 3))[i.val]'(by simp)

theorem twice {prog : Program 4 (Fin (n+1) × Fin (n+1) → Bool)}
    (works : ∀ x, eval prog x = Triangle.odd (join (labels duplicate n) x)) :
    (n+1)^3 ≤ prog.length := by
  apply full (team := fun i => i.val % 2 == 0) _ _ works
  · decide +kernel
  · decide +kernel

end Pinwheel.Collective.Interaction.Graph
