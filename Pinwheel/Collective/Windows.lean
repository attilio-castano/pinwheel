import Pinwheel.Collective.FilterSeries

/-! A column is true when every owner releases D. A window ends at
j when each of the last d+1 columns ending there was true. -/
namespace Pinwheel.Collective.Filter

def prev (x : Word) : Word
  | 0 => false
  | i+1 => x i

def window (x : Word) : Nat → Word
  | 0 => x
  | d+1 => fun j => x j && prev (window x d) j

def tally (x : Word) (k d : Nat) := total (window x d) k

variable {x : Word} {i j k d e : Nat}

theorem consecutive (x : Word) (d j : Nat) :
    window x d j ↔ d ≤ j ∧ ∀ i, i ≤ d → x (j-i) := by
  induction d generalizing j
  · simp [window]
  rename_i d ih
  cases j
  · simp [window, prev]
  rename_i j
  rw [window, Bool.and_eq_true, prev, ih]
  constructor
  · rintro ⟨endAt, bound, each⟩
    refine ⟨by omega, ?_⟩
    intro i hi
    cases i
    · exact endAt
    rename_i i
    simpa only [Nat.succ_sub_succ] using each i (by omega)
  rintro ⟨bound, each⟩
  refine ⟨each 0 (by omega), by omega, ?_⟩
  intro i hi
  simpa only [Nat.succ_sub_succ] using each (i+1) (by omega)

theorem tally_bound (x : Word) (k d : Nat) : tally x k d ≤ k-d := by
  induction k
  · simp [tally, total]
  rename_i k ih
  unfold tally at *
  rw [total]
  cases yes : window x d k
  · rw [Bool.toNat_false]; omega
  have le := ((consecutive x d k).mp yes).1
  rw [Bool.toNat_true]; omega

theorem shorter (ok : window x (d+1) j) : window x d j := by
  obtain ⟨bound, xs⟩ := (consecutive x _ _).mp ok
  exact (consecutive _ _ _).mpr ⟨by omega, fun i h => xs _ (by omega)⟩

def atLeast (x : Word) (d j : Nat) := window x d j && !x (j+1)
def exactSize (x : Word) (d j : Nat) := atLeast x d j && !window x (d+1) j

theorem shifted (x : Word) (k d : Nat) :
    tally x (k+1) (d+1) + total (atLeast x d) k = tally x k d := by
  induction k
  · simp [total, tally, window, prev]
  rename_i k ih
  unfold tally at *
  simp only [total]
  rw [show window x (d+1) (k+1) = (x (k+1) && window x d k) by rfl]
  unfold atLeast at *
  simp only [total] at ih
  cases x (k+1) <;> cases window x d k <;> simp <;> omega

theorem differences (sentinel : x k = false) (d : Nat) :
    tally x k (d+1) + total (atLeast x d) k = tally x k d := by
  have next := shifted x k d
  unfold tally at *
  rw [total] at next
  have no : window x (d+1) k = false := by simp [window, sentinel]
  simpa [no] using next

theorem histogram (x : Word) (k d : Nat) :
    total (atLeast x (d+1)) k + total (exactSize x d) k = total (atLeast x d) k := by
  induction k
  · rfl
  rename_i k ih
  simp only [total]
  have h : (atLeast x (d+1) k).toNat + (exactSize x d k).toNat = (atLeast x d k).toNat := by
    unfold exactSize atLeast
    cases yes : window x (d+1) k
    · simp
    simp [shorter yes]
  omega

end Pinwheel.Collective.Filter
