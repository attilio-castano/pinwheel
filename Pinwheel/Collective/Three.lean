import Pinwheel.Collective.Greedy

/-! A tight hit count for serial addition with independently
chosen masks at every tick. This example intentionally omits
the transmitter's cell and boundary restrictions. -/
namespace Pinwheel.Collective.Greedy

def left (b : Bool) (i : Nat) : Bool :=
  Nat.testBit (if b then 0x24d36 else 0x245ad) i

def right (b : Bool) (i : Nat) : Bool :=
  Nat.testBit (if b then 0x244b6 else 0x2492d) i

def events : Bool → Bool → Bool → List Nat
  | false, false, false => [0,5,14]
  | false, false, true => [3,8,14]
  | false, true, false => [2,7,14]
  | false, true, true => [5,10,17]
  | true, false, false => [2,8,14]
  | true, false, true => [5,11,17]
  | true, true, false => [1,10,17]
  | true, true, true => [4,10,17]

/-- Sample at tick 8. Release in ticks 4 through 6 after each hit. -/
def sample (xs : List Nat) : Bool :=
  xs.any (fun i => i + 4 ≤ 8 && 8 ≤ i + 6)

def phase (b : Bool) : Nat := if b then 3 else 0

def carry (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

private theorem first_iff {s : Nat → Bool} {q h : Nat} :
    First s q h ↔ (q ≤ h ∧ s h ∧ ∀ i : Fin h, q ≤ i.val → s i.val = false) := by
  constructor
  · intro f
    refine ⟨f.eligible, f.active, fun i e => ?_⟩
    cases hi : s i.val
    · rfl
    · exact False.elim (Nat.not_le_of_gt i.isLt (f.earliest i.val e hi))
  · rintro ⟨e, active, before⟩
    refine ⟨e, active, fun t a hit => ?_⟩
    apply Nat.le_of_not_gt
    intro lt
    have := before ⟨t, lt⟩ a
    simp [hit] at this

local instance (s : Nat → Bool) (q h : Nat) : Decidable (First s q h) :=
  decidable_of_iff _ first_iff.symm

@[instance_reducible] private def checkPath (s : Nat → Bool) (p q : Nat) (xs : List Nat) (t : Nat) :
    Decidable (Path s p q xs t) :=
  match xs with
  | [] => inferInstanceAs (Decidable (t = q))
  | h :: hs =>
    letI := checkPath s p (h+p) hs t
    inferInstanceAs (Decidable (First s q h ∧ Path s p (h+p) hs t))

attribute [local instance] checkPath

theorem three (a b c : Bool) :
    Plays (joint (left a) (right b)) 5 (phase c) 3 (19 + phase (carry a b c))
      sample (a ^^ b ^^ c) := by
  refine ⟨events a b c, ?_⟩
  decide +revert +kernel

/-- The early phase represents carry zero. All decisions may
depend on the entire history of hits in the column. -/
def Adder (n : Nat) : Prop :=
  ∃ (l r : Bool → Nat → Bool) (p f : Nat) (enc : Bool → Nat) (read : List Nat → Bool),
    enc false < enc true ∧
    ∀ a b c, Plays (joint (l a) (r b)) p (enc c) n (f + enc (carry a b c))
      read (a ^^ b ^^ c)

theorem sufficient : Adder 3 := by
  exact ⟨left, right, 5, 19, phase, sample, by decide, three⟩

private theorem one {s : Nat → Bool} {p q t : Nat} {out : List Nat → Bool} {b : Bool}
    (h : Plays s p q 1 t out b) : ∃ x, First s q x ∧ x + p = t := by
  obtain ⟨xs, len, path, _ignored⟩ := h
  cases xs <;> simp at len
  rename_i x xs
  subst xs
  exact ⟨x, path.1, Eq.symm path.2⟩

theorem necessary {n : Nat} (h : Adder n) : 3 ≤ n := by
  obtain ⟨l, r, p, f, enc, out, order, works⟩ := h
  by_cases h : 3 ≤ n
  · exact h
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · obtain ⟨xs, len, _, eq⟩ := works false false false
    obtain ⟨ys, llen, _, ne⟩ := works false false true
    simp at len llen
    simp [len] at eq
    simp [llen, eq] at ne
  · obtain ⟨_, k, ke⟩ := one (works false false true)
    obtain ⟨_, e, ee⟩ := one (works false true false)
    obtain ⟨_, z, ze⟩ := one (works false true true)
    exact (no_one (f := f) order k ke e ee z ze).elim
  · exact (no_two (f := f) order (works false false true) (works false true false)
      (works true false false) (works true true false) (works true true true)).elim

end Pinwheel.Collective.Greedy
