import Pinwheel.Collective.OptionsRead

/-! The loop has two outputs. Sample the prefix once per
window, or count the outward strobes, including the final blank. -/
namespace Pinwheel.Collective.Options

open Classical Pooling

variable {n k m : Nat} {i : Fin n} {b : Fin k} {a : Fin m}
variable {p : Sheet n k m → Prop} {s : Sheet n k m}
variable {first : Fin n → Fin k → Fin m} {z : Nat → Prop} {r j : Nat}

structure First (s : Sheet n k m) (r : Nat) : Prop where
  le : r ≤ n
  best : ∀ i, feasible s i → r ≤ i.val
  hit : ∀ h : r < n, feasible s ⟨r,h⟩

structure Run (first : Fin n → Fin k → Fin m) (p : Sheet n k m → Prop) (z : Nat → Prop) : Prop where
  start : ¬z 0
  step : ∀ i : Fin n, z (i.val+1) ↔ next first p (z i.val) i

noncomputable def hits (z : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k+1 => hits z k + bit (z k)

theorem firstOf (s : Sheet n k m) : ∃ r, First s r := by
  let f (t : Nat) := t = n ∨ ∃ h : t < n, feasible s ⟨t,h⟩
  obtain ⟨r,yes,least⟩ := leastOf f n (Or.inl rfl)
  refine ⟨r,least n (Or.inl rfl),fun i h => least i.val (Or.inr ⟨i.isLt,h⟩),?_⟩
  intro lt
  rcases yes with eq|⟨_,hit⟩
  · omega
  exact hit

theorem First.exists (best : First s r) : r < n ↔ ∃ i, feasible s i := by
  refine ⟨fun lt => ⟨_,best.hit lt⟩,?_⟩
  rintro ⟨i,yes⟩
  exact Nat.lt_of_le_of_lt (best.best i yes) i.isLt

theorem First.succ (best : First s r) (i : Fin n) :
    r < i.val+1 ↔ r < i.val ∨ feasible s i := by
  constructor
  · intro le
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ le) with lt|eq
    · exact Or.inl lt
    subst r
    exact Or.inr (best.hit i.isLt)
  rintro (lt|hit)
  · omega
  exact Nat.lt_succ_of_le (best.best i hit)

theorem Run.prefix (h : Run first p z) (best : First (mergeAll p) r) (le : j ≤ n) :
    z j ↔ r < j := by
  induction j
  · simp [h.start]
  rename_i j ih
  have lt : j < n := le
  exact (h.step ⟨j,lt⟩).trans ((next.eq _ _ _ _).trans
    ((or_congr (ih (by omega)) Iff.rfl).trans (best.succ ⟨j,lt⟩).symm))

theorem Run.count (h : Run first p z) (best : First (mergeAll p) r) (le : j ≤ n+1) :
    hits z j = j-(r+1) := by
  induction j
  · simp [hits]
  rename_i j ih
  rw [hits,ih (by omega),bit,propext (h.prefix best (j := j) (by omega))]
  split <;> omega

theorem Run.balance (h : Run first p z) (best : First (mergeAll p) r) :
    hits z (n+1) + r = n := by
  rw [h.count best (Nat.le_refl _)]
  have := best.le
  omega

end Pinwheel.Collective.Options
