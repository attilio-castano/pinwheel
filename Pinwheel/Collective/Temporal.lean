import Std

/-! Sampling one ordinary open-drain bit, or measuring the gap between
two events. The latter mechanism uses one pulse train and one sampler.
The times below are raw edge indices on a common clock. -/
namespace Pinwheel.Collective.Temporal

/-- Either output polarity is allowed. -/
def pulse (start stop : Nat) (inside outside : Bool) (x y : Nat) : Bool :=
  if x + start ≤ y ∧ y ≤ x + stop then inside else outside

/-- Any two pairs of event times, arbitrarily far from the origin. At
least four clocks between consecutive X events and between consecutive
Y events. Each input bit is free to change in either direction. -/
def Rearms (period x₀ x₁ : Nat) : Prop :=
  x₀ + 4 ≤ period + x₁ ∧ x₁ + 4 ≤ period + x₀

/-- To read different polarities on the two diagonals with a low or
high phase of at least two ticks, one track must shift by at least two.
Use input order and the four required outcomes to rule out a shorter
period. Neither track has to encode true as its earlier event. -/
theorem xor_period {period x₀ x₁ y₀ y₁ start stop : Nat} {i o : Bool}
    (xc : Rearms period x₀ x₁) (yc : Rearms period y₀ y₁)
    (width : start < stop)
    (zz : pulse start stop i o x₀ y₀ = false)
    (zo : pulse start stop i o x₀ y₁ = true)
    (oz : pulse start stop i o x₁ y₀ = true)
    (oo : pulse start stop i o x₁ y₁ = false) :
    6 ≤ period := by
  unfold Rearms at xc yc
  cases i <;> cases o <;> simp [pulse] at zz zo oz oo
  all_goals omega

/-- Arbitrary local encoding at each sender. A passive observer can
use either polarity or even a constant decoder. -/
theorem one_sample (a b decode : Bool → Bool)
    (good : ∀ p q, decode (a p && b q) = (p ^^ q)) : False := by
  have h : ∀ x y z w u v : Bool, ¬((if x && z then v else u) = false ∧
      (if x && w then v else u) = true ∧ (if y && z then v else u) = true ∧
      (if y && w then v else u) = false) := by decide +kernel
  apply h (a false) (a true) (b false) (b true) (decode false) (decode true)
  have map (p : Bool) : (if p then decode true else decode false) = decode p := by cases p <;> rfl
  simp only [map, good]
  decide

structure Shape where
  timing : Fin 3
  swap : Bool
  ix : Bool
  iy : Bool
  inside : Bool
  outside : Bool

def Shape.low (s : Shape) : Nat := if s.timing = 1 then 2 else 1
def Shape.high (s : Shape) : Nat := if s.timing = 2 then 2 else 1

def Shape.x (s : Shape) (a b : Bool) : Nat :=
  if (if s.swap then b else a) ^^ s.ix then 0 else 1

def Shape.y (s : Shape) (a b : Bool) : Nat :=
  if (if s.swap then a else b) ^^ s.iy then 4 else 6

def Shape.value (s : Shape) (a b : Bool) : Bool :=
  pulse (s.high + 3) (s.high + 3 + s.low) s.inside s.outside (s.x a b) (s.y a b)

private theorem cover : ∀ z w u v : Bool,
    ∃ k : Fin 3, ∃ r p q i o : Bool,
      let s : Shape := ⟨k, r, p, q, i, o⟩
      s.value false false = z ∧ s.value false true = w ∧
      s.value true false = u ∧ s.value true true = v := by
  decide +kernel

theorem universal (f : Bool → Bool → Bool) : ∃ s : Shape, s.value = f := by
  obtain ⟨k,r,p,q,i,o,h₀,h₁,h₂,h₃⟩ := cover (f false false) (f false true)
    (f true false) (f true true)
  refine ⟨⟨k,r,p,q,i,o⟩, ?_⟩
  funext a b
  cases a <;> cases b <;> assumption

abbrev Track := Nat → Bool

def X (s : Shape) (a b : Track) (j : Nat) := 6*j + s.x (a j) (b j)
def Y (s : Shape) (a b : Track) (j : Nat) := 6*j + s.y (a j) (b j)

variable {s : Shape} {a b : Track} {j k n : Nat}

private theorem steps (s : Shape) : 1 ≤ s.low ∧ 1 ≤ s.high ∧ s.low + s.high ≤ 3 := by
  simp only [Shape.low, Shape.high]
  split <;> split <;> omega

private theorem xrange (s : Shape) (a b : Track) (j : Nat) :
    6*j ≤ X s a b j ∧ X s a b j ≤ 6*j + 1 := by
  unfold X Shape.x
  split <;> split <;> omega

private theorem yrange (s : Shape) (a b : Track) (j : Nat) :
    6*j + 4 ≤ Y s a b j ∧ Y s a b j ≤ 6*j + 6 := by
  unfold Y Shape.y
  split <;> split <;> omega

/-- X is asserted from Xⱼ through 6j+1, Y from Yⱼ through 6j+6.
Both guards start polling again strictly after the old window ends
and in time for the first clock of the new one. -/
theorem rearm (s : Shape) (a b : Track) (j : Nat) :
    let c := X s a b j + s.high + s.low + 2
    let d := Y s a b j + 4
    6*j + 1 < c ∧ c ≤ X s a b (j+1) ∧ 6*j + 6 < d ∧ d ≤ Y s a b (j+1) := by
  have := steps s
  have := xrange s a b j
  have := xrange s a b (j+1)
  have := yrange s a b j
  have := yrange s a b (j+1)
  omega

def Covers (s : Shape) (a b : Track) (k t : Nat) : Prop :=
  X s a b k + s.high + 3 ≤ t ∧ t ≤ X s a b k + s.high + 3 + s.low

/-- Only a pulse from position j can affect sample j. This also
excludes a following terminal pulse, even at the earliest X time. -/
theorem isolated (h : Covers s a b k (Y s a b j)) : k = j := by
  have := steps s
  have := xrange s a b k
  have := yrange s a b j
  unfold Covers at h
  omega

/-- Restrict to the n payload pulses. The extra cell makes the last
one full length. -/
def AtSample (s : Shape) (a b : Track) (n j : Nat) : Prop :=
  ∃ k, k < n ∧ Covers s a b k (Y s a b j)

theorem sampled (bound : j < n) :
    AtSample s a b n j ↔
      s.x (a j) (b j) + (s.high + 3) ≤ s.y (a j) (b j) ∧
      s.y (a j) (b j) ≤ s.x (a j) (b j) + (s.high + 3 + s.low) := by
  have localHit : AtSample s a b n j ↔ Covers s a b j (Y s a b j) := by
    constructor
    · rintro ⟨k, _, h⟩
      exact isolated h ▸ h
    · exact fun h => ⟨j, bound, h⟩
  rw [localHit]
  simp [Covers, X, Y, Nat.add_assoc]

theorem stream (f : Bool → Bool → Bool) :
    ∃ s : Shape, ∀ a b : Track, ∀ n j : Nat, j < n →
      ∀ output : Bool, ((AtSample s a b n j → output = s.inside) ∧
        (¬AtSample s a b n j → output = s.outside)) → output = f (a j) (b j) := by
  obtain ⟨s, rfl⟩ := universal f
  refine ⟨s, ?_⟩
  rintro a b n j bound output h
  unfold Shape.value pulse
  simp only [sampled bound] at h
  split
  · exact h.1 ‹_›
  · exact h.2 ‹_›

end Pinwheel.Collective.Temporal
