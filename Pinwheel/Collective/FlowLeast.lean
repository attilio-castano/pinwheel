import Init

/-! First witness in a discrete order. Used for jobs and for clock edges. -/
namespace Pinwheel.Collective.Flow.Line

def Least (P : Nat → Prop) (k : Nat) := P k ∧ ∀ j < k, ¬P j

variable {P : Nat → Prop} {a b : Nat}

theorem least (h : P a) : ∃ k, Least P k := by
  induction a using Nat.strongRecOn
  rename_i n ih
  by_cases earlier : ∃ m < n, P m
  · obtain ⟨m,t,p⟩ := earlier
    exact ih m t p
  exact ⟨n,h,fun m t p => earlier ⟨m,t,p⟩⟩

theorem Least.first (h : Least P a) (b0 : P b) : a ≤ b := by
  exact Nat.le_of_not_lt (fun e => h.2 b e b0)

theorem Least.unique (h : Least P a) (v : Least P b) : a = b := by
  exact Nat.le_antisymm (h.first v.1) (v.first h.1)

end Pinwheel.Collective.Flow.Line
