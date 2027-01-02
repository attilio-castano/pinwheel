import Init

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

/-- Reordering or repeating a date has no effect. -/
theorem mex_congr (e : ∀ k, k ∈ l ↔ k ∈ r) : mex l = mex r := by
  rw [code]
  simpa only [e] using code.mp (rfl : mex r = mex r)

/-- Announcing the first vacancy reserves it. Inserting it into a list
with arbitrary repeats leaves exactly one absent date before the next. -/
theorem reserve {a b : Nat} :
    mex l = a ∧ mex (a :: l) = b ↔
      a < b ∧ a ∉ l ∧ b ∉ l ∧ ∀ j < b, (j ∉ l ↔ j = a) := by
  rw [code,code]
  simp only [List.mem_cons,not_or]
  constructor
  · rintro ⟨⟨free,full⟩,⟨ne,next⟩,hit⟩
    have lower : ¬b < a := fun lt => next (full b lt)
    refine ⟨by omega,free,next,?_⟩
    intro j lt
    exact ⟨fun h => (hit j lt).resolve_right h,fun e => e.symm ▸ free⟩
  rintro ⟨lt,free,next,only⟩
  refine ⟨⟨free,?_⟩,⟨Nat.ne_of_gt lt,next⟩,?_⟩
  · intro j h
    exact Decidable.byContradiction fun miss => (Nat.ne_of_lt h) ((only j (Nat.lt_trans h lt)).mp miss)
  intro j h
  by_cases m : j ∈ l
  · exact Or.inr m
  exact Or.inl ((only j h).mp m)

end Pinwheel.Collective.Flow.Date
