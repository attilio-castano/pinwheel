import Pinwheel.Collective.Palette

/-! Stack the two alphabets. A request d uses the first d copies
of its bit. The number of slots depends only on the public limits. -/
namespace Pinwheel.Collective.Feedback.Palette

open Rate Index Weight

def line (s : Bool) (d : Digit → Nat) : Nat → Word
  | 0 => []
  | n+1 => line s d n ++ word s (fun q => decide (n < d q))

def code (d : Bool → Digit → Nat) (a b : Nat) :=
  line false (d false) a ++ line true (d true) b

def base (a b : Nat) (t : Bool) := a*fee false t + b*fee true t

variable (s : Bool) (d : Digit → Nat) (n : Nat)

theorem length : (line s d n).length = n*size s := by
  induction n
  · simp [line]
  rename_i n ih
  rw [line, List.length_append, ih, Nat.succ_mul]
  simp [word]

theorem fixed (q : Digit) : run (phase q) (line s d n) = phase q := by
  induction n
  · rfl
  rename_i n ih
  rw [line, Feedback.append, ih]
  exact (programmable s _ q).1

theorem unit (q : Digit) (t : Bool) (u : Digit → Bool) :
    charge t (phase q) (word s u) = fee s t + ((t == s) && u q).toNat := by
  have lt : q.val < 36 := by omega
  rw [← represented, ← counted lt, (checked s u q).2]

theorem paid (q : Digit) (t : Bool) :
    charge t (phase q) (line s d n) = n*fee s t +
      if t = s then min n (d q) else 0 := by
  induction n
  · simp [line,charge]
  rename_i n ih
  rw [line, charge_append, fixed, unit, ih, Nat.succ_mul]
  by_cases same : t = s
  · by_cases more : n < d q <;> simp [same, more] <;> omega
  simp [same]

variable {a b : Nat} {costs : Bool → Digit → Nat}

theorem encoded_size (costs : Bool → Digit → Nat) (a b : Nat) :
    (code costs a b).length = 53*a + 60*b := by
  rw [code, List.length_append, length, length]
  simp [size, Nat.mul_comm]

theorem encoded (lo : ∀ q, costs false q ≤ a) (hi : ∀ q, costs true q ≤ b) (q : Digit) :
    run (phase q) (code costs a b) = phase q ∧
    ∀ t, charge t (phase q) (code costs a b) = base a b t + costs t q := by
  rw [code, Feedback.append, fixed]
  refine ⟨fixed _ _ _ q, fun t => ?_⟩
  rw [charge_append, fixed, paid, paid, base]
  cases t <;> simp [Nat.min_eq_right (lo q), Nat.min_eq_right (hi q)] <;> omega

def bound (x : Fee) (t : Bool) :=
  (x t 0).natAbs + (x t 1).natAbs + (x t 2).natAbs + (x t 3).natAbs + (x t 4).natAbs

def shift (x : Fee) (t : Bool) (q : Digit) :=
  ((bound x t : Int) + x t q).toNat

theorem shifted (x : Fee) (t : Bool) (q : Digit) :
    shift x t q ≤ 2*bound x t ∧ (shift x t q : Int) = (bound x t : Int) + x t q := by
  have split : ∀ i : Digit, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  unfold shift bound
  rcases split q with rfl | rfl | rfl | rfl | rfl <;> omega

theorem common (x : Fee) : Offers id id x x := by
  let a := 2*bound x false
  let b := 2*bound x true
  refine Offers.both (u := code (shift x) a b) (k := fun t => (base a b t : Int) + bound x t) ?_
  intro q
  obtain ⟨same, payment⟩ := encoded (a := a) (b := b) (costs := shift x)
    (fun i => (shifted x false i).1) (fun i => (shifted x true i).1) q
  refine ⟨same, fun t => ?_⟩
  rw [payment, Int.natCast_add, (shifted x t q).2, Int.add_assoc]

end Pinwheel.Collective.Feedback.Palette
