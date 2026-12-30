import Std

/-! Feedback through earlier positions. A position can be a raw
clock or a logical slot. All simultaneous outputs at one position
are a single value of α. A strictly causal network has a unique
trace, with any finite prefix obtained by finite iteration. -/
namespace Pinwheel.Collective

abbrev Trace (α : Type) := Nat → α

variable {α : Type}

def Earlier (u v : Trace α) (n : Nat) := ∀ j, j < n → u j = v j

structure Causal (α : Type) where
  update : Trace α → Trace α
  prior : ∀ u v n, Earlier u v n → update u n = update v n

namespace Causal

variable (s : Causal α) (seed : Trace α)

def iterate : Nat → Trace α
  | 0 => seed
  | n+1 => s.update (iterate n)

def solve (t : Nat) := s.iterate seed (t+1) t

def Fixed (u : Trace α) := ∀ t, u t = s.update u t

theorem stable {k l n : Nat} {u v : Trace α} (a : n ≤ k) (b : n ≤ l) :
    Earlier (s.iterate u k) (s.iterate v l) n := by
  induction n generalizing k l
  · exact fun j h => False.elim (Nat.not_lt_zero _ h)
  rename_i n ih
  cases k <;> cases l <;> try omega
  rename_i k l
  intro t lo
  rw [iterate, iterate]
  apply s.prior
  exact fun j hj => ih (k := k) (l := l) (by omega) (by omega) j (by omega)

theorem segment (n : Nat) : Earlier (s.iterate seed n) (s.solve seed) n := by
  intro j lt
  exact s.stable (n := j+1) lt (Nat.le_refl _) j (by omega)

theorem fixed : s.Fixed (s.solve seed) := by
  intro t
  exact s.prior _ _ t (s.segment seed t)

theorem unique {u v : Trace α} (a : s.Fixed u) (b : s.Fixed v) : u = v := by
  funext t
  induction t using Nat.strongRecOn
  rename_i t ih
  exact (a t).trans ((s.prior u v t ih).trans (b t).symm)

end Causal
end Pinwheel.Collective
