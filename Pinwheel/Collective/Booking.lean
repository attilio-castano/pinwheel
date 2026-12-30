import Pinwheel.Collective.Orientation

/-! A line of participants gives one set of approvals per date.
Even stages are checkpoints. Odd stages require one idle date.
The stage after the last checkpoint is the next job's first.
Arbitrary additional waits are permitted. -/
namespace Pinwheel.Collective.Booking

open Cycle

abbrev Day := Nat → Bool

def width (m : Nat) := 2*m-1

def enabled (d : Day) (j : Nat) := j % 2 == 1 || d (j/2)

def step (m : Nat) (x : Nat) (d : Day) := x + (enabled d (x % width m)).toNat

def best (m : Nat) (ds : List Day) (x : Nat) := ds.foldl (step m) x

/-- Specification of a schedule, including the option of waiting
even with unanimous approval. Progress k means k stages finished. -/
inductive Can (m : Nat) : Nat → List Day → Nat → Prop where
  | done (x) : Can m x [] x
  | idle {x ds z} (d) : Can m x ds z → Can m x (d::ds) z
  | take {x d ds z} : enabled d (x % width m) → Can m (x+1) ds z → Can m x (d::ds) z

variable {m x y z i : Nat} {d : Day} {ds : List Day}

theorem cons (m x) (d : Day) (ds : List Day) :
    best m (d::ds) x = best m ds (step m x d) := by
  rfl

theorem append (m x) (ds es : List Day) :
    best m (ds ++ es) x = best m es (best m ds x) := by
  simp [best]

theorem stepWithin (m x : Nat) (d : Day) : x ≤ step m x d ∧ step m x d ≤ x+1 := by
  unfold step
  cases enabled d (x % width m) <;> simp

theorem stepOrder (m : Nat) (d : Day) (h : x ≤ y) : step m x d ≤ step m y d := by
  by_cases eq : x = y
  · exact eq ▸ Nat.le_refl _
  have := stepWithin m x d
  have := stepWithin m y d
  omega

theorem lift (m : Nat) (ds : List Day) : Lift (width m) (best m ds) := by
  induction ds
  · exact ⟨fun _ _ h => h, fun _ => rfl⟩
  rename_i d ds ih
  constructor
  · exact fun _ _ h => ih.order _ _ (stepOrder m d h)
  intro i
  rw [cons, cons]
  have eq : step m (i+width m) d = step m i d + width m := by simp only [step, Nat.add_mod_right]; omega
  rw [eq, ih.period]

theorem attains (m x : Nat) (ds : List Day) : Can m x ds (best m ds x) := by
  induction ds generalizing x
  · exact .done x
  rename_i d ds ih
  rw [cons]
  cases h : enabled d (x % width m)
  · simpa [step, h] using Can.idle d (ih x)
  simpa [step, h] using Can.take h (ih (x+1))

theorem Can.optimal (h : Can m x ds z) : z ≤ best m ds x := by
  induction h
  · exact Nat.le_refl _
  · rename_i x ds z d _ ih; exact Nat.le_trans ih ((lift m ds).order _ _ (stepWithin m x d).1)
  rename_i x d ds z yes _ ih
  simpa [cons, step, yes] using ih

theorem jobs (h : Can m x ds z) : z / width m ≤ best m ds x / width m := by
  exact Nat.div_le_div_right h.optimal

theorem progress (m x : Nat) (ds : List Day) :
    x ≤ best m ds x ∧ best m ds x ≤ x + ds.length := by
  induction ds generalizing x
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  rename_i d ds ih
  rw [cons, List.length_cons]
  have := ih (step m x d)
  have := stepWithin m x d
  omega

theorem turns (m x b) (ds : List Day) :
    best m ds (x + width m * b) = best m ds x + width m * b := by
  induction b
  · simp
  rename_i b ih
  rw [Nat.mul_succ, ← Nat.add_assoc, (lift m ds).period, ih, Nat.add_assoc]

/-- The first k entries suffice to rebuild the whole optimum map. -/
theorem panel (m x) (ds : List Day) :
    best m ds x = best m ds (x % width m) + width m * (x / width m) := by
  rw [← turns, Nat.mod_add_div]

theorem compose (m x) (ds es : List Day) :
    best m (ds ++ es) x = best m es (best m ds x % width m) + width m * (best m ds x / width m) := by
  rw [append, ← panel]

theorem span (a : x ≤ y) (b : y ≤ x + width m) (ds : List Day) :
    best m ds x ≤ best m ds y ∧ best m ds y ≤ best m ds x + width m := by
  have h := lift m ds
  rw [← h.period]
  exact ⟨h.order _ _ a, h.order _ _ b⟩

/-- Removing one approval can lose at most one whole job, even
when it changes every subsequent choice. -/
theorem sensitivity (pos : 0 < width m) (ds es : List Day) (d e : Day) (x) :
    best m (ds ++ d::es) x / width m ≤ best m (ds ++ e::es) x / width m + 1 := by
  rw [append, append, cons, cons, ← Nat.add_div_right _ pos]
  apply Nat.div_le_div_right
  rw [← (lift m es).period]
  apply (lift m es).order
  have := stepWithin m (best m ds x) d
  have := stepWithin m (best m ds x) e
  omega

/-- All m entries can be queried independently by the previous history. -/
theorem identifies (hm : 0 < m) {e : Day}
    (eq : ∀ j, j < width m → step m j d = step m j e) (hi : i < m) : d i = e i := by
  have bound : 2*i < width m := by unfold width; omega
  have h := eq (2*i) bound
  simp [step, enabled, Nat.mod_eq_of_lt bound] at h
  cases hd : d i <;> cases he : e i <;> simp_all

end Pinwheel.Collective.Booking
