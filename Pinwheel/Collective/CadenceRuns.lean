import Pinwheel.Collective.StagesDivisors

/-! The common divisor concerns only runs that precede a grant. -/
namespace Pinwheel.Collective.Cadence

open Cycle Stages

variable {k d q r i j m n : Nat} {u w : List Bool} {b : Bool} {f : Nat → Nat}

def runs : Nat → List Bool → Nat
  | _,[] => 0
  | q,true::w => runs (q+1) w
  | q,false::w => Nat.gcd q (runs 0 w)

theorem first (pos : 0 < k) (w : List Bool) :
    served k 0 (false::w) = 1+served k 0 w := by
  have := Stages.split pos [false] w
  simpa [served,hits,cons,tick] using this

theorem pass (valid : q < k) (skip : q ≠ 0 ∨ b = true) (w : List Bool) :
    served k q (b::w) = served k (rotate k q) w := by
  have := Stages.split valid [b] w
  have a : act k [b] q = rotate k q := by
    cases q
    · rw [skip.resolve_left (by simp)]
      rfl
    rfl
  have z : served k q [b] = 0 := by
    cases q
    · rw [skip.resolve_left (by simp)]
      simp [served,hits,cons,tick]
      omega
    simp [served,hits,cons,tick]
    omega
  rwa [List.singleton_append,z,a,Nat.zero_add] at this

theorem turn (valid : q < k) : rotate k q < k := by
  unfold rotate
  split <;> omega

theorem bound (valid : q < k) (w : List Bool) : served k q w ≤ w.count false := by
  induction w generalizing q
  · simp [served,hits]
  rename_i b w ih
  by_cases move : q = 0 ∧ b = false
  · obtain ⟨rfl,rfl⟩ := move
    rw [first valid]
    have := ih valid
    simp <;> omega
  rw [pass valid (b := b) (by cases b <;> simp_all)]
  have := ih (turn valid)
  cases b <;> simp <;> omega

theorem keep (valid : q < k) (div : k ∣ n+q) : k ∣ n+1+rotate k q := by
  unfold rotate
  split
  · rename_i eq
    rw [eq,Nat.add_zero] at div
    rw [show n+1+(k-1) = n+k by omega]
    exact Nat.dvd_add div (Nat.dvd_refl _)
  rw [show n+1+(q-1) = n+q by omega]
  exact div

theorem exactFit (valid : q < k) (div : k ∣ n+q) (w : List Bool) :
    served k q w = w.count false ↔ k ∣ runs n w := by
  induction w generalizing q n
  · simp [served,hits,runs]
  rename_i b w ih
  cases b
  · rw [runs,Nat.dvd_gcd_iff]
    cases q
    · rw [first valid]
      have h : k ∣ n := div
      have tail := ih (q := 0) (n := 0) valid (Nat.dvd_zero _)
      rw [Nat.add_comm 1]
      simp [h,tail]
    rename_i q
    have no : ¬ k ∣ n := fun h => by
      have d := (Nat.dvd_add_iff_right h).mpr div
      have := Nat.eq_zero_of_dvd_of_lt d valid
      omega
    rw [pass valid (Or.inl (by omega))]
    have := bound (turn valid) w
    simp [no] <;> omega
  rw [runs,pass valid (Or.inr rfl)]
  simpa using ih (turn valid) (keep valid div)

theorem clean (pos : 0 < k) (w : List Bool) :
    served k 0 w = w.count false ↔ k ∣ runs 0 w := by
  exact exactFit pos (n := 0) (Nat.dvd_zero _) w

end Pinwheel.Collective.Cadence
