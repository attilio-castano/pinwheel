import Pinwheel.Collective.FormulaCount

/-! Apply the same rule at every independent position. Power laws
for unanimous acceptance and for existence of a common option. -/
namespace Pinwheel.Collective.Formula

open Classical Conversation Crossing

variable {A B X : Type} {v w : Bool} {n m : Nat}
variable {f : Query A} {g : Query B} {p : Index A} {q : Index B}

def every (f : Query A) (n : Nat) : Query (Fin n → A) :=
  fun x y => ∀ i, f (x i) (y i)

def someAt (f : Query A) (n : Nat) : Query (Fin n → A) :=
  fun x y => ∃ i, f (x i) (y i)

def unpair (x : Fin (n+1) → A) := (x 0,fun i : Fin n => x i.succ)

variable {a : Count}

theorem Rated.step (u : Rated f a) {b : Count} (rest : Rated (every f n) b) :
    Rated (every f (n+1)) (a.product b) := by
  apply ((u.product rest).via unpair stitch (fun t => rfl)).iff
  intro x y
  constructor
  · rintro ⟨first,others⟩ i
    cases i using Fin.cases
    · exact first
    exact others _
  intro all
  exact ⟨all 0,fun i => all i.succ⟩

theorem Rated.unanimous (u : Rated f ⟨true,m⟩) (n : Nat) :
    Rated (every f n) ⟨true,m^n⟩ := by
  induction n
  · rw [Nat.pow_zero]
    apply (constantYes (Fin.elim0 (α := A))).iff
    exact fun _ _ => iff_of_true trivial fun i => Fin.elim0 i
  rename_i n ih
  rw [Nat.pow_succ,Nat.mul_comm]
  simpa [Count.product,Count.pos] using u.step ih

theorem Rated.any (u : Rated f ⟨false,m⟩) (n : Nat) :
    Rated (someAt f n) ⟨false,m^n⟩ := by
  have dual : Rated (Formula.neg f) ⟨true,m⟩ := u.neg
  apply (dual.unanimous n).neg.iff
  simp [Formula.neg,every,someAt]

theorem Rated.unanimousOff (u : Rated f ⟨false,m+1⟩) (n : Nat) (pos : 0 < n) :
    Rated (every f n) ⟨false,m^n+1⟩ := by
  induction n
  · contradiction
  rename_i n ih
  by_cases zero : n = 0
  · subst n
    rw [Nat.pow_one]
    apply (u.via (fun x : Fin 1 → A => x 0) (fun y _ => y) (fun _ => rfl)).iff
    intro x y
    simp [Formula.via,every,Fin.forall_fin_succ]
  rw [Nat.pow_succ,Nat.mul_comm]
  simpa [Count.product,Count.pos] using u.step (ih (by omega))

theorem Rated.anyOn (u : Rated f ⟨true,m+1⟩) (n : Nat) (pos : 0 < n) :
    Rated (someAt f n) ⟨true,m^n+1⟩ := by
  have dual : Rated (Formula.neg f) ⟨false,m+1⟩ := u.neg
  apply (dual.unanimousOff n pos).neg.iff
  simp [Formula.neg,every,someAt]

end Pinwheel.Collective.Formula
