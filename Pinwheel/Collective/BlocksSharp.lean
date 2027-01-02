import Pinwheel.Collective.BlocksConverse

/-! No shorter test works for every family. It suffices to permit isolated holes. -/
namespace Pinwheel.Collective.Blocks

open Cycle

variable {p d q i j k m n r s t : Nat} {u v w : List Bool} {b : Bool}
variable {x y z : List Bool} {F G : Nat → Nat → Nat}
variable {S : List Bool → Prop} {us vs : List (List Bool)}

def Isolated (p : Nat) (u : List Bool) :=
  u.length = p ∧ ∀ i, i+1 < p → u[i]? = some true ∨ u[i+1]? = some true

def hole (p i : Nat) := List.ofFn fun t : Fin p => decide (t.val ≠ i)

theorem holeIsolated (p i : Nat) : Isolated p (hole p i) := by
  refine ⟨List.length_ofFn,?_⟩
  intro k hi
  simp [hole,hi,show k < p by omega]
  omega

theorem noTick (p : Nat) : ¬ Common p (Isolated p) := by
  rintro ⟨i,lt,ok⟩
  have := ok _ (holeIsolated p i)
  simp [hole,lt] at this

theorem shortSeries (all : ∀ w ∈ us, Isolated p w) (pos : 0 < d) (left : q+us.length < p) :
    hits (p*d) q (series p d us) = us.length := by
  induction us generalizing q
  · simp [series,hits]
  rename_i u us ih
  have one := all u (by simp)
  rw [List.length_cons] at left
  obtain ⟨i,hi,h⟩ : ∃ i, i ≤ q+1 ∧ First u q i := by
    rcases one.2 q (by omega) with a|b
    · exact ⟨q,by omega,Nat.le_refl _,a,fun t lo hi => by omega⟩
    exact earliest b (by omega)
  have tail := ih (fun v h => all v (by simp [h])) (q := i) (by omega)
  obtain ⟨hit,step⟩ := h.tested one.1 pos
  rw [show series p d (u::us) = test p d u ++ series p d us from rfl,
    hits_append,hit,step,tail,List.length_cons,Nat.add_comm]

theorem exactLength (width : 0 < p) (pos : 0 < d) :
    (∀ S, Metered p S → Pass p d n S → Common p S) ↔ p ≤ n := by
  constructor
  · intro ok
    apply Classical.byContradiction
    intro no
    exact noTick p (ok _ (fun _ h => h.1) (fun _ len fam => shortSeries fam pos (by omega)))
  intro le S size all
  exact (exactTest width pos size).mp (fun u len => all u (Nat.le_trans len le))

end Pinwheel.Collective.Blocks
