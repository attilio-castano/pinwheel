import Init

/-! One wait and one sample measure a collective spread. See examples/spread.py.
Each device emits the same low pulse shifted by its own reading and path delay.
All times refer to the listener's raw pin. No sender ID is encoded. -/
namespace Pinwheel.Collective.Flow.Spread

structure Bus (I : Type) where
  reading : I → Nat
  delay : I → Nat
  origin : Nat
  pitch : Nat
  width : Nat
  slack : Nat
  rangeBound : ∀ i, pitch * reading i ≤ width
  delayBound : ∀ i, delay i ≤ slack
  separated : 2 * slack < pitch
  positive : 0 < width

namespace Bus

variable {I : Type} (b : Bus I)

def start (i : I) := b.origin + b.pitch * b.reading i + b.delay i

def low (t : Nat) := ∃ i, b.start i ≤ t ∧ t < b.start i + b.width

def first (t : Nat) := b.low t ∧ ∀ s, s < t → ¬b.low s

def fits (k : Nat) := ∀ i j, b.reading i ≤ b.reading j + k

def sample (t k : Nat) := t + b.width + b.pitch * k + b.slack

theorem correct {t : Nat} (edge : b.first t) (k : Nat) :
    ¬b.low (b.sample t k) ↔ b.fits k := by
  have earliest : ∀ i, t ≤ b.start i := fun i =>
    Nat.le_of_not_gt fun h => edge.2 _ h ⟨i, Nat.le_refl _, Nat.lt_add_of_pos_right b.positive⟩
  obtain ⟨a, ha, _⟩ := edge.1
  constructor
  · intro high i j
    apply Nat.le_of_not_gt
    intro wrong
    have gap := Nat.mul_le_mul_left b.pitch (show b.reading j + k + 1 ≤ b.reading i from wrong)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at gap
    apply high
    refine ⟨i, ?_⟩
    have hj := earliest j
    have cover := b.rangeBound i
    have di := b.delayBound i
    have dj := b.delayBound j
    have sep := b.separated
    unfold sample start at *
    omega
  · rintro fits ⟨i, _, h⟩
    have bound := Nat.mul_le_mul_left b.pitch (fits i a)
    rw [Nat.mul_add] at bound
    have di := b.delayBound i
    unfold sample start at *
    omega

private theorem prefixEdge {n : Nat} (h : b.low n) : ∃ t, t ≤ n ∧ b.first t := by
  induction n using Nat.strongRecOn
  rename_i n ih
  by_cases earlier : ∃ s, s < n ∧ b.low s
  · obtain ⟨s, lt, hs⟩ := earlier
    obtain ⟨t, le, ht⟩ := ih s lt hs
    exact ⟨t, Nat.le_trans le (Nat.le_of_lt lt), ht⟩
  exact ⟨n, Nat.le_refl _, h, fun s lt hs => earlier ⟨s, lt, hs⟩⟩

theorem deadline (i : I) : ∃ t, t ≤ b.origin + b.width + b.slack ∧ b.first t := by
  obtain ⟨t, ht, first⟩ := b.prefixEdge (n := b.start i)
    ⟨i, Nat.le_refl _, Nat.lt_add_of_pos_right b.positive⟩
  have bound := b.rangeBound i
  have delay := b.delayBound i
  unfold start at ht
  exact ⟨t, by omega, first⟩

end Bus

/-- The whole low waveform of two senders, with time zero at the first low. -/
def view (pitch width x dx y dy t : Nat) : Prop :=
  let a := pitch * x + dx
  let b := pitch * y + dy
  let u := min a b + t
  (a ≤ u ∧ u < a + width) ∨ (b ≤ u ∧ u < b + width)

/-- When spacing is too small, an equal and an unequal pair have the
same view. An absolute clock or a different encoding could still help. -/
theorem collision {pitch slack : Nat} (bad : pitch ≤ 2 * slack) (width : Nat) :
    ∃ i j, i ≤ slack ∧ j ≤ slack ∧
      view pitch width 0 0 0 j = view pitch width 0 i 1 0 := by
  refine ⟨min slack pitch, pitch - slack, Nat.min_le_left _ _, ?_, ?_⟩
  · omega
  funext t
  apply propext
  simp only [view, Nat.mul_zero, Nat.mul_one]
  omega

end Pinwheel.Collective.Flow.Spread
