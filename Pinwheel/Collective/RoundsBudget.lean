import Std

/-! A discrete price per coordinate. Each forced rise pays one unit of that price. -/
namespace Pinwheel.Collective.Rounds

variable {m q n r t i j k v b : Nat}

abbrev Row := Nat → Nat
abbrev Offers := Nat → Row

def mass : Nat → Row → Nat
  | 0, _ => 0
  | m+1, x => mass m x + x m

def span : Nat → Nat → Nat
  | 0, t => min t 1
  | r+1, t => mass t (fun i => span r (i+1))

def set (x : Nat → α) (j : Nat) (v : α) : Nat → α := fun k => if k=j then v else x k

def zero : Row := fun _ => 0

def unit (j v : Nat) := set zero j v

variable {x y z : Row}

theorem mass_const (m t : Nat) : mass m (fun _ => t) = m*t := by
  induction m
  · simp [mass]
  rename_i m ih
  rw [mass,ih,Nat.succ_mul]

theorem mass_set (x : Row) (hj : j < m) (v : Nat) :
    mass m (set x j v) + x j = mass m x + v := by
  suffices aux : ∀ n, mass n (set x j v) + (if j < n then x j else 0) =
      mass n x + (if j < n then v else 0) by simpa only [if_pos hj] using aux m
  intro n
  induction n
  · simp [mass]
  rename_i n ih
  rw [mass,mass]
  unfold set at *
  split <;> split <;> split at ih <;> subst_vars <;> omega

theorem mass_pos (h : 0 < mass m x) : ∃ j, j < m ∧ 0 < x j := by
  induction m
  · simp [mass] at h
  rename_i m ih
  rw [mass] at h
  by_cases live : 0 < x m
  · exact ⟨m,by omega,live⟩
  obtain ⟨j,hj,more⟩ := ih (by omega)
  exact ⟨j,by omega,more⟩

@[simp] theorem span_zero (r : Nat) : span r 0 = 0 := by
  cases r <;> simp [span,mass]

theorem span_succ (r t : Nat) : span (r+1) (t+1) = span (r+1) t + span r (t+1) := by
  rfl

theorem span_one (t : Nat) : span 1 t = t := by
  induction t
  · rfl
  rename_i t ih
  rw [span_succ,ih,span]
  omega

theorem span_step (r t : Nat) : span r t ≤ span r (t+1) := by
  cases r
  · simp [span]; omega
  rename_i r
  rw [span_succ]
  omega

theorem span_turn (r t : Nat) : span r t ≤ span (r+1) t := by
  cases t
  · simp
  rename_i t
  rw [span_succ]
  omega

theorem span_dec (r t : Nat) : span (r+1) (t-1) + span r t = span (r+1) t := by
  cases t
  · simp
  rename_i t
  exact (span_succ r t).symm

end Pinwheel.Collective.Rounds
