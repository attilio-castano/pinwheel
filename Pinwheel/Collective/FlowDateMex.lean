import Pinwheel.Collective.FlowDateDelay

/-! A single gate computes the first date with no appointment. -/
namespace Pinwheel.Collective.Flow.Date

variable {m n k j i : Nat} {l r : List Nat}

def mex (l : List Nat) : Nat :=
  ((List.range (l.length+1)).find? fun i => decide (i ∉ l)).getD 0

theorem spec (l : List Nat) :
    mex l ∉ l ∧ mex l ≤ l.length ∧ ∀ i < mex l, i ∈ l := by
  unfold mex
  cases e : (List.range (l.length+1)).find? fun i => decide (i ∉ l)
  · have h : List.range (l.length+1) ⊆ l := by
      intro i a
      simpa using List.find?_eq_none.mp e i a
    have t := List.nodup_range.length_le_of_subset h
    rw [List.length_range] at t; omega
  simpa [List.find?_range_eq_some,List.mem_range,Nat.lt_succ_iff] using e

theorem avoids : mex l ∉ l := by
  exact (spec _).1

theorem bound : mex l ≤ l.length := by
  exact (spec _).2.1

theorem prior (e : j < mex l) : j ∈ l := by
  exact (spec l).2.2 j e

theorem code : mex l = k ↔ k ∉ l ∧ ∀ j < k, j ∈ l := by
  constructor
  · rintro rfl
    exact ⟨avoids,fun _ => prior⟩
  rintro ⟨n,h⟩
  rcases Nat.lt_trichotomy (mex l) k with e|e|e
  · exact False.elim (avoids (h _ e))
  · exact e
  exact False.elim (n (prior e))

theorem numeral : mex (List.range m) = m := by
  simp [code]

end Pinwheel.Collective.Flow.Date
