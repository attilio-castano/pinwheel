import Pinwheel.Collective.AdmitCost

/-! The full edge list is attainable by simultaneous private offers. -/
namespace Pinwheel.Collective.Admit

open Inhibit

variable {i j k m n t b : Nat} {e : Graph} {r : Request}
  {g : Group Nat} {h : List Nat} {s : States Nat}

def encode (n : Nat) (e : Graph) : Message (edges n) :=
  fun k => (List.range n).any (fun j =>
    (List.range j).any (fun i => rank j i == k.val && e j i))

theorem row_le {j' i' : Nat} (lt : i < j) (eq : rank j i = rank j' i') :
    j' ≤ j := by
  apply Nat.le_of_not_gt
  intro h
  have a := valid lt h
  rw [eq] at a
  unfold rank at a
  omega

theorem cell {j' i' : Nat} (lt : i < j) (lt' : i' < j') (eq : rank j i = rank j' i') :
    j = j' ∧ i = i' := by
  have a := Nat.le_antisymm (row_le lt' eq.symm) (row_le lt eq)
  subst j'
  unfold rank at eq
  exact ⟨rfl,Nat.add_left_cancel eq⟩

theorem recover (e : Graph) (lt : i < j) (bound : j < n) :
    graph (encode n e) j i = e j i := by
  apply Bool.eq_iff_iff.mpr
  simp [graph,valid lt bound,encode]
  constructor
  · rintro ⟨j',_,i',lt',eq,p⟩
    obtain ⟨rfl,rfl⟩ := cell lt' lt eq
    exact p
  · exact fun p => ⟨j,bound,i,lt,rfl,p⟩

theorem same (e : Graph) (r : Request) (le : m ≤ n) :
    greedy (graph (encode n e)) r m = greedy e r m := by
  induction m
  · rfl
  rename_i m ih
  have a : conflict (graph (encode n e)) m = conflict e m := by
    funext i
    by_cases lt : i < m
    · simp [conflict,recover e lt le]
    · simp [conflict,lt]
  rw [greedy,greedy,ih (by omega)]
  simp [admit,blocked,a]

def achievable (n : Nat) : Fixed n (edges n) where
  enc := encode n
  dec := fun r msg => parity (graph msg) r n
  correct e r := by simp [parity,same e r (Nat.le_refl n)]

theorem sharp (n : Nat) :
    Nonempty (Fixed n (edges n)) ∧ ∀ b, Nonempty (Fixed n b) → edges n ≤ b := by
  exact ⟨⟨achievable n⟩,fun _ p => p.elim Fixed.lower⟩

end Pinwheel.Collective.Admit
