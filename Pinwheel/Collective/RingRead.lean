import Pinwheel.Collective.RingUniversal

/-! A full scan leaves the state intact. One sample gives the row
and one sample per threshold gives a comparison with the index. -/
namespace Pinwheel.Collective.Feedback.Ring

open Cycle PairClock

variable {i j m n : Nat}

def observe (p : Place m) := samples (period m) (point p) (on (width m))

def tap (p : Place m) (i : Nat) := (high m (point p) i).u

theorem scan_at (s : Joint) (bound : i < n) :
    (samples (period m) s (on n))[i]? = some (high m s i).u := by
  induction i generalizing n s
  · cases n
    · omega
    rfl
  rename_i i ih
  cases n
  · omega
  exact ih (one m s) (Nat.lt_of_succ_lt_succ bound)

theorem probe (p : Place m) (bound : i < width m) :
    (observe p)[i]? = some (tap p i) := scan_at _ bound

@[simp] theorem side (p : Place m) : tap p 0 = !p.1 := by
  cases p with | mk b j => cases b <;> simp [tap, point, L, R, apply_ite Joint.u, dark]

private theorem stepOff (m j : Nat) : (one m (L j)).u = false := by
  cases j
  · rfl
  rw [left]
  rfl

private theorem after (m j : Nat) : high m (L j) (2*(j+1)+1) = L m := by
  rw [Nat.mul_succ, show 2*j+2+1 = 2*j+3 by omega, add, descend m (Nat.le_refl _),
    Nat.sub_self]
  rw [next _ 2, left_end, next _ 1, across, last _ 0, none, restart]

theorem odd (h : n ≤ m) (j : Nat) :
    (high m (L j) (2*n+1)).u = decide (j < n) := by
  by_cases le : n ≤ j
  · rw [last, descend m le, stepOff, decide_eq_false (by omega)]
  rw [show 2*n+1 = 2*(j+1)+1+2*(n-(j+1)) by omega, add, after,
    descend _ (by omega), decide_eq_true (by omega)]
  rfl

theorem even (h : n ≤ m+1) (j : Nat) :
    (high m (L j) (2*n)).u = decide (n ≤ j) := by
  by_cases le : n ≤ j
  · rw [descend m le, decide_eq_true le]
    rfl
  rw [decide_eq_false le]
  by_cases eq : n = j+1
  · rw [eq, Nat.mul_succ, add, descend m (Nat.le_refl _), Nat.sub_self,
      next _ 1, left_end, last _ 0, none, across]
    rfl
  rw [show 2*n = 2*(j+1)+1+(2*(n-(j+2))+1) by omega, add, after,
    last, descend _ (by omega), stepOff]

theorem oddR (h : n ≤ m) (j : Nat) :
    (high m (R m j) (2*n+1)).u = decide (n ≤ j) := by
  rw [next, edge_R, even (by omega)]

theorem evenR (h : n ≤ m) (j : Nat) :
    (high m (R m j) (2*n+2)).u = decide (j < n) := by
  rw [next, edge_R, odd h]

/-- A probe at offset 2n+1 compares the index with n. -/
theorem threshold (p : Place m) (h : n ≤ m) :
    tap p (2*n+1) = (p.1 ^^ decide (p.2.val < n)) := by
  obtain ⟨b, j⟩ := p
  cases b <;> simp [tap, point, odd h, oddR h]
  grind

def probes (m : Nat) : List Nat := 0 :: (List.range m).map (fun t => 2*t+3)

def Identifies (m : Nat) (xs : List Nat) :=
  ∀ p q : Place m, (∀ t ∈ xs, tap p t = tap q t) → p = q

@[simp] theorem probe_count (m : Nat) : (probes m).length = m+1 := by
  simp [probes]

theorem in_width (a : i ∈ probes m) : i < width m := by
  simp [probes] at a
  unfold width
  grind

theorem enough (m : Nat) : Identifies m (probes m) := by
  intro p q equal
  have same : p.1 = q.1 := by simpa using equal 0 (by simp [probes])
  have test : ∀ t < m, p.2.val ≤ t ↔ q.2.val ≤ t := by
    intro t ht
    have mem : 2*(t+1)+1 ∈ probes m := by
      simp [probes, Nat.mul_succ]; exact ⟨t, ht, rfl⟩
    have obs := equal _ mem
    rw [threshold p ht, threshold q ht, same] at obs
    simpa [Nat.lt_succ_iff] using obs
  apply Prod.ext same
  apply Fin.ext
  have := test p.2.val
  have := test q.2.val
  omega

theorem recover : Function.Injective (observe (m := m)) := by
  intro p q obs
  apply enough m
  intro i h
  have eq := congrArg (fun xs : List Bool => xs[i]?) obs
  simpa only [probe _ (in_width h), Option.some.injEq] using eq

def bucket (i : Nat) := (i-1)/2

private theorem middle (h : i < width m) :
    i = 0 ∨ (∃ n ≤ m, i = 2*n+1) ∨ ∃ n ≤ m, i = 2*n+2 := by
  unfold width at h
  by_cases hi : i = 0
  · exact .inl hi
  by_cases parity : i%2 = 0
  · exact .inr (.inr ⟨i/2-1, by omega, by omega⟩)
  exact .inr (.inl ⟨i/2, by omega, by omega⟩)

private theorem boundary (h : i < width m) (diff : bucket i ≠ 0) :
    tap (rtop m) i = tap (false, (0 : IndexAt m)) i := by
  unfold bucket at diff
  rcases middle h with rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
  · omega
  · simp [tap, rtop, top, point, oddR hn, odd hn, hn, show 0 < n by omega]
  change (high m (R m m) (2*n+2)).u = (high m (L 0) (2*n+2)).u
  rw [evenR hn, ← Nat.mul_succ, even (Nat.succ_le_succ hn)]
  grind

private theorem adjacent (h : i < width m) (hj : j < m) (diff : bucket i ≠ j+1) :
    tap (true, (⟨j, by omega⟩ : IndexAt m)) i =
      tap (true, (⟨j+1, by omega⟩ : IndexAt m)) i := by
  unfold bucket at diff
  rcases middle h with rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
  · simp
  · simp only [tap, point, if_true, oddR hn]
    grind
  simp only [tap, point, if_true, evenR hn]
  grind

/-- One fixed set of taps must work for all input states. Every
adjacent pair on the right forces a separate choice, as does the
pair across the end of the scan. -/
theorem necessary {xs : List Nat} (h : Identifies m xs)
    (bounds : ∀ i ∈ xs, i < width m) : m+1 ≤ xs.length := by
  suffices List.range (m+1) ⊆ xs.map bucket by
    simpa using List.nodup_range.length_le_of_subset this
  intro j mem
  have hj := List.mem_range.mp mem
  apply Classical.byContradiction
  intro absent
  have diff : ∀ i ∈ xs, bucket i ≠ j := fun i hi eq =>
    absent (List.mem_map.mpr ⟨i, hi, eq⟩)
  cases j
  · have bad := h (rtop m) (false, 0) (fun i hi => boundary (bounds i hi) (diff i hi))
    simp [rtop] at bad
  rename_i j
  have bad := h (true, ⟨j, by omega⟩) (true, ⟨j+1, hj⟩)
    (fun i hi => adjacent (bounds i hi) (Nat.lt_of_succ_lt_succ hj) (diff i hi))
  simp [Fin.ext_iff] at bad

end Pinwheel.Collective.Feedback.Ring
