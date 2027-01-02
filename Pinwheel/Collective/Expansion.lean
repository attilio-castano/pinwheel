import Pinwheel.Collective.Orientation

/-! A constructive simulation with ordinary TX body and boundary.
Logical period k uses physical stride k*k. Here a high is active.
One logical tick costs k transmitted symbols, each k+1 clocks.
No event is forced from outside the symbol stream. -/
namespace Pinwheel.Collective.Cycle

def symbol (k : Nat) (b : Bool) := List.replicate k b ++ [true]

def codes (k : Nat) (w : List Bool) :=
  w.flatMap fun b => b :: on (k-1)

def waveform (k : Nat) (w : List Bool) := w.flatMap (symbol k)

variable {k n q : Nat}

theorem span (k n : Nat) : waveform k (on n) = on ((k+1)*n) := by
  induction n
  · simp [on, waveform]
  rename_i n ih
  have s : symbol k true = on (k+1) := by simp [on, symbol, List.replicate_succ']
  rw [show on (n+1) = true :: on n by simp [on, List.replicate_succ]]
  change symbol k true ++ waveform k (on n) = _
  rw [ih, s]
  simp only [on, List.replicate_append_replicate, Nat.mul_succ, Nat.add_comm]

theorem slot (b : Bool) (pos : 0 < k) :
    waveform k (b :: on (k-1)) = List.replicate k b ++ on (k*k) := by
  change symbol k b ++ waveform k (on (k-1)) = _
  rw [span, symbol, List.append_assoc, on, on, List.singleton_append, ← List.replicate_succ]
  have nonzero := Nat.mul_pos pos pos
  have len : (k+1)*(k-1)+1 = k*k := by rw [Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
  rw [len]

private theorem scaled (b : Bool) (r : q < k) :
    act (k*k) (List.replicate k b) (k*q) = k * tick k q b := by
  cases b
  · change act (k*k) (off k) (k*q) = _
    simp [tick, Nat.mul_sub]
  change act (k*k) (on k) (k*q) = _
  by_cases z : q = 0
  · subst q
    have le : k ≤ k*k := Nat.le_mul_of_pos_right k r
    rw [Nat.mul_zero, cross r le]
    simp [tick, Nat.mul_sub]
  have le : k ≤ k*q := Nat.le_mul_of_pos_right k (by omega)
  rw [short _ le]
  simp [tick, z, Nat.mul_sub]

theorem simulate (w : List Bool) (r : q < k) :
    act (k*k) (waveform k (codes k w)) (k*q) = k * act k w q := by
  induction w generalizing q
  · rfl
  rename_i b w ih
  have pos : 0 < k := by omega
  have next : tick k q b < k := closed [b] r
  have one : waveform k (codes k (b :: w)) =
      waveform k (b :: on (k-1)) ++ waveform k (codes k w) := by
    simp only [codes, waveform, List.flatMap_cons, List.flatMap_append]
  rw [one, slot b pos, append, append, scaled b r, turn (Nat.mul_lt_mul_of_pos_left next pos), cons]
  exact ih next

theorem cost (w : List Bool) (pos : 0 < k) :
    (codes k w).length = k*w.length := by
  induction w
  · simp [codes]
  rename_i b w ih
  change ((b :: on (k-1)) ++ codes k w).length = _
  rw [List.length_append, List.length_cons, List.length_cons, ih, Nat.mul_succ, on, List.length_replicate]
  omega

/-- The construction needs k physical symbols per abstract tick.
Its event budget must be supplied separately. -/
theorem encode {f : Nat → Nat} (pos : 0 < k) (h : Oriented k f) :
    ∃ tx : List Bool, tx.length < k*(k*k+k) ∧
      ∀ i, i < k → act (k*k) (waveform k tx) (k*i) = k*f i := by
  obtain ⟨w, len, ok⟩ := sufficient pos h
  refine ⟨codes k w, ?_, fun i hi => ?_⟩
  · rw [cost _ pos]
    exact Nat.mul_lt_mul_of_pos_left len pos
  rw [simulate w hi, ok i hi]

/-- Conversely, even arbitrary raw ticks on a finer phase lattice
cannot break cyclic order if the outputs return to these phases. -/
theorem restrict {r : Nat} {f : Nat → Nat} (pos : 0 < k) (scale : 0 < r) (w : List Bool)
    (ok : ∀ i, i < k → act (r*k) w (r*i) = r*f i) : Oriented k f := by
  obtain ⟨g, h, eq⟩ := necessary (Nat.mul_pos scale pos) w
  refine ⟨fun i => g (r*i) / r, ⟨?_, ?_⟩, ?_⟩
  · intro i j le
    exact Nat.div_le_div_right (h.order _ _ (Nat.mul_le_mul_left _ le))
  · intro i
    rw [Nat.mul_add, h.period, Nat.add_mul_div_left _ _ scale]
  intro i hi
  rw [← Nat.mod_mul_right_div_self, ← eq _ (Nat.mul_lt_mul_of_pos_left hi scale), ok i hi,
    Nat.mul_div_cancel_left _ scale]

theorem symbols_iff {f : Nat → Nat} (pos : 0 < k) :
    (∃ tx : List Bool, ∀ i, i < k → act (k*k) (waveform k tx) (k*i) = k*f i) ↔
      Oriented k f := by
  constructor
  · rintro ⟨tx, ok⟩
    exact restrict pos pos _ ok
  intro h
  obtain ⟨tx, _, eq⟩ := encode pos h
  exact ⟨tx, eq⟩

end Pinwheel.Collective.Cycle
