import Pinwheel.Timing.Sampling

/-! A return-to-zero stream preceded by a falling marker. With a
simultaneous launch and sample the receiver sees the old value.
Use any common integer time unit. -/
namespace Pinwheel.Collective.Line
open Pinwheel.Timing

/-- First sampling tick strictly after an edge. -/
def seen (edge period phase : Nat) := firstSample period (edge+1-phase)

variable {p r n phase : Nat}

theorem seen_range (t : Nat) (pos : 0 < r) (initial : phase ≤ t) :
    t < phase + seen t r phase * r ∧ phase + seen t r phase * r ≤ t+r := by
  have h := firstSample_spec r (t+1-phase) pos
  unfold seen
  omega

theorem first (t k : Nat) (pos : 0 < r) :
    k < seen t r phase ↔ phase + k*r ≤ t := by
  rw [seen, lt_firstSample_iff _ _ _ pos]
  omega

def age (p r phase : Nat) := phase + seen (352*p) r phase * r - 352*p

/-- The marker goes high after TX tick 348 and low after tick 352.
The second wait can begin two RX ticks after the first. The low
before the first data value lasts two TX ticks. -/
theorem starts (pos : 0 < r) (slow : r ≤ 2*p) (init : phase < r) :
    seen (348*p) r phase + 2 ≤ seen (352*p) r phase ∧
    1 ≤ age p r phase ∧ age p r phase ≤ r ∧
    phase + seen (352*p) r phase * r ≤ 354*p := by
  have rise := seen_range (phase := phase) (348*p) pos (by omega)
  have fall := seen_range (phase := phase) (352*p) pos (by omega)
  refine ⟨?_, by unfold age; omega⟩
  apply (first (phase := phase) _ _ pos).2
  rw [Nat.succ_mul]
  omega

/-- Every residual age in 1..r occurs at some starting phase. -/
theorem realized (pos : 0 < r) (slow : r ≤ 2*p) (a : Nat) (lo : 1 ≤ a) (hi : a ≤ r) :
    ∃ phase < r, age p r phase = a := by
  let f := (352*p+a) % r
  let k := (352*p+a) / r
  have offset : f + k*r = 352*p+a := by
    rw [Nat.mul_comm k]
    exact Nat.mod_add_div _ _
  have init : f < r := Nat.mod_lt _ pos
  refine ⟨f,init,?_⟩
  have obs := seen_range (phase := f) (352*p) pos (by omega)
  have idx : seen (352*p) r f = k := by
    rcases Nat.lt_trichotomy (seen (352*p) r f) k with lt|eq|gt
    · have step := Nat.mul_le_mul_right r (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at step
      omega
    · exact eq
    have old := (first _ _ pos).mp gt
    omega
  unfold age
  rw [idx, offset]
  omega

/-- Interval relative to the marker's falling transition. Jitter or
additional relative timing variation can consume g units either way. -/
def openAt (p i g t : Nat) :=
  (2+4*i)*p + g < t ∧ t+g ≤ (5+4*i)*p

def reads (p r n g : Nat) :=
  ∀ phase < r, ∀ i < n, openAt p i g (age p r phase + (3+4*i)*r)

theorem all_ages (pos : 0 < r) (slow : r ≤ 2*p) (g : Nat) :
    reads p r n g ↔ ∀ a, 1 ≤ a → a ≤ r →
      ∀ i < n, openAt p i g (a + (3+4*i)*r) := by
  refine ⟨fun good a lo hi => ?_, fun good f init => ?_⟩
  · obtain ⟨f,init,rfl⟩ := realized pos slow a lo hi
    exact good f init
  have ok := (starts pos slow init).2
  exact good _ ok.1 ok.2.1

/-- A slower receiver. The latest first low and last data observation
give the exact limiting inequality. -/
theorem slower (d g : Nat) (pos : 0 < p) (length : 0 < n) (slow : d ≤ p) :
    reads p (p+d) n g ↔ 4*n*d + g ≤ p := by
  rw [all_ages (by omega) (by omega)]
  refine ⟨fun h => ?_, fun budget a lo hi i lt => ?_⟩
  · have last := (h (p+d) (by omega) (Nat.le_refl _) (n-1) (by omega)).2
    have index : 4*n = 4*(n-1) + 4 := by omega
    rw [index, Nat.add_mul]
    simp only [Nat.mul_add, Nat.add_mul] at last
    omega
  have drift := Nat.mul_le_mul_right d (show 4*i+4 ≤ 4*n by omega)
  rw [Nat.add_mul] at drift
  simp only [openAt, Nat.mul_add, Nat.add_mul]
  omega

/-- A faster receiver. A coincident sample still reads the old value,
so the lost unit of endpoint error is on the opposite side. -/
theorem faster (d g : Nat) (pos : 0 < r) (length : 0 < n) :
    reads (r+d) r n g ↔ (4*n-1)*d + g ≤ r+d := by
  rw [all_ages pos (by omega)]
  refine ⟨fun h => ?_, fun budget a lo hi i lt => ?_⟩
  · have last := (h 1 (by omega) pos (n-1) (by omega)).1
    have index : 4*n-1 = 4*(n-1) + 3 := by omega
    rw [index, Nat.add_mul]
    simp only [Nat.mul_add, Nat.add_mul] at last
    omega
  have drift := Nat.mul_le_mul_right d (show 4*i+3 ≤ 4*n-1 by omega)
  rw [Nat.add_mul] at drift
  simp only [openAt, Nat.mul_add, Nat.add_mul]
  omega

/-- A raw serial bit is driven after edge 354 + 4i and remains
through the sample coincident with edge 357 + 4i. -/
def sends (p n : Nat) (word wire : Nat → Bool) :=
  ∀ i < n, ∀ t, (354+4*i)*p < t → t ≤ (357+4*i)*p → wire t = word i

/-- Lane zero reads three ticks after the marker's first low,
lane one seven ticks later than that low. Each then strides by eight. -/
def atLane (p r phase : Nat) (lane : Fin 2) (j : Nat) :=
  phase + (seen (352*p) r phase + 3 + 4*lane.val + 8*j) * r

theorem lane (word wire : Nat → Bool) (g : Nat) (pos : 0 < r) (slow : r ≤ 2*p)
    (init : phase < r) (send : sends p n word wire) (good : reads p r n g)
    (l : Fin 2) (j : Nat) (idx : 2*j+l.val < n) (t : Nat)
    (early : atLane p r phase l j ≤ t+g) (late : t ≤ atLane p r phase l j+g) :
    wire t = word (2*j+l.val) := by
  have after := (seen_range (phase := phase) (352*p) pos (by omega)).1
  obtain ⟨lo,hi⟩ := good _ init _ idx
  unfold age at lo hi
  unfold atLane at early late
  apply send _ idx
  all_goals simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at lo hi early late ⊢
  all_goals omega

theorem limits :
    reads 4100 4101 1025 0 ∧ ¬reads 4099 4100 1025 0 ∧
    reads 4099 4098 1025 0 ∧ ¬reads 4098 4097 1025 0 := by
  have up (p : Nat) (h : 1 ≤ p) : reads p (p+1) 1025 0 ↔ 4100 ≤ p :=
    slower 1 0 h (by decide) h
  have down (r : Nat) (h : 1 ≤ r) : reads (r+1) r 1025 0 ↔ 4099 ≤ r+1 :=
    faster 1 0 h (by decide)
  exact ⟨(up 4100 (by decide)).mpr (by decide), mt (up 4099 (by decide)).mp (by decide),
    (down 4098 (by decide)).mpr (by decide), mt (down 4097 (by decide)).mp (by decide)⟩

end Pinwheel.Collective.Line
