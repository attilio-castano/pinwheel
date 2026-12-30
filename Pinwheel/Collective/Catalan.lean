import Pinwheel.Collective.SynthesisBoundary

/-! Ordered rules, parallel resolution and serial composition. Use a finite chain on the integer cover. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {f g w : Map} {k b i j r s z : Int} {n t : Nat}

structure Rule (k : Int) (f : Map) : Prop where
  valid : ∀ i, 0 ≤ i → i < k → 0 ≤ f i ∧ f i ≤ i
  mono : ∀ i j, 0 ≤ i → i ≤ j → j < k → f i ≤ f j

def both (f g : Map) : Map := fun i => min (f i) (g i)

def seq (f g : Map) : Map := fun i => g (f i)

theorem Rule.id (k) : Rule k _root_.id := by
  exact ⟨fun _ lo _ => ⟨lo,Int.le_refl _⟩,fun _ _ _ le _ => le⟩

theorem Rule.parallel (a : Rule k f) (d : Rule k g) : Rule k (both f g) := by
  constructor
  · intro i low hi; have := a.valid i low hi; have := d.valid i low hi; unfold both; omega
  intro i j lo le hi
  have := a.mono i j lo le hi
  have := d.mono i j lo le hi
  unfold both; omega

theorem Rule.serial (a : Rule k f) (d : Rule k g) : Rule k (seq f g) := by
  constructor
  · intro i lo hi
    have := a.valid i lo hi
    have := d.valid (f i) (by omega) (by omega)
    unfold seq; omega
  intro i j lo le hi
  have := a.valid i lo (by omega)
  have := a.valid j (by omega) hi
  exact d.mono _ _ (by omega) (a.mono i j lo le hi) (by omega)

theorem before (f g h) : seq f (both g h) = both (seq f g) (seq f h) := by
  rfl

theorem after {h : Map} (a : Rule k f) (d : Rule k g) (o : Rule k h) (lo : 0 ≤ i) (hi : i < k) :
    seq (both f g) h i = both (seq f h) (seq g h) i := by
  have := a.valid i lo hi
  have := d.valid i lo hi
  simp only [both,seq]
  rcases Int.le_total (f i) (g i) with le | ge
  · rw [Int.min_eq_left le, Int.min_eq_left (o.mono _ _ (by omega) le (by omega))]
  rw [Int.min_eq_right ge,Int.min_eq_right (o.mono _ _ (by omega) ge (by omega))]

/-- One threshold f(i) > j with 0 ≤ j < i < k. -/
structure Cell (k i j : Int) : Prop where
  low : 0 ≤ j
  lt : j < i
  high : i < k

/-- A placement on the integer line. Both origins and the duration
are public. The position table is independent of the rule. -/
structure Frame (k b : Int) (n : Nat) (w : Map) where
  positive : 0 < k
  repeats : ∃ m, Period k m w
  spot : Int → Int → Int
  fits : ∀ i j, Cell k i j → b+i ≤ spot i j ∧ spot i j ≤ b+n+j
  allowed : ∀ i j, Cell k i j → w (spot i j + 1) = w (spot i j)+1
  order : ∀ i j r s, Cell k i j → Cell k r s → i < r → j < s → spot i j < spot r s

variable (a : Frame k b n w)

/-- The short program holds the permission while its position
passes through a moving interval of levels. -/
def Frame.Hold (f : Map) (t : Nat) (z : Int) : Prop :=
  ∃ i j, Cell k i j ∧ f i ≤ j ∧ b+t+j < a.spot i j ∧ a.spot i j ≤ b+t+i ∧
    a.spot i j%k = z%k

open Classical in
noncomputable def Frame.letter (f : Map) (t : Nat) (z : Int) :=
  if a.Hold f t z then z else z+1

theorem Frame.parallel (f g t z) : a.Hold (both f g) t z ↔ a.Hold f t z ∨ a.Hold g t z := by
  constructor
  · rintro ⟨i,j,c,hit,p⟩
    unfold both at hit
    by_cases le : f i ≤ j
    · exact Or.inl ⟨i,j,c,le,p⟩
    exact Or.inr ⟨i,j,c,by omega,p⟩
  rintro (⟨i,j,c,hit,p⟩|⟨i,j,c,hit,p⟩) <;> exact ⟨i,j,c,by unfold both; omega,p⟩

theorem Frame.permitted (h : a.Hold f t z) : w (z+1) = w z+1 := by
  obtain ⟨i,j,c,_,_,_,eq⟩ := h
  obtain ⟨m,p⟩ := a.repeats
  have law := a.allowed i j c
  have step (x : Int) : w (x+1)-w x = w (x%k+1)-w (x%k) := by
    have e : x%k+1+(x/k)*k = x+1 := by
      have := Int.emod_add_mul_ediv x k
      rw [Int.mul_comm k] at this
      omega
    rw [← e,p.translate,p.reduce x]
    omega
  have := step (a.spot i j)
  rw [eq,← step] at this
  omega

theorem Frame.date (f t) : Date k w (a.letter f t) := by
  constructor
  · intro x; unfold letter; split <;> omega
  · intro x h
    unfold letter; split
    · rename_i hold; have := a.permitted hold; omega
    rfl
  intro z
  have eq : a.Hold f t (z+k) ↔ a.Hold f t z := by simp [Hold, Int.add_emod_right]
  unfold letter
  split <;> split <;> first | omega | grind

end Pinwheel.Collective.Catalan
