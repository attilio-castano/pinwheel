import Pinwheel.Collective.PriorityPublic

/-! Identify the unique winning class by interval membership and read every payload bit. -/
namespace Pinwheel.Collective.Priority

open Inhibit Election Alphabet Radix

variable {ι : Type} {g : Group ι} {s : States ι} {i j : ι}
  {n w k t x y z l b : Nat} {r : Nat → Nat}
  {p : ι → Entry}

def Owns (r : Nat → Nat) (x y : Nat) :=
  base r x ≤ y ∧ y < base r x + 2^r x

theorem fits (r : Nat → Nat) (p : ι → Entry) (g : Group ι) (w : Nat) :
    answer r p g w < 2^w := by
  simpa [answer,code_size] using Anchor.seen_lt g initial ((code r p w).map packet)

theorem all_bits (a : Top p g i) (inside : Inside p g n) (lim : used r n ≤ 2^w) (k : Nat) :
    (answer r p g w).testBit k =
      if k < r (p i).rank then flags p g (p i).rank k else (base r (p i).rank).testBit k := by
  by_cases e : k < w
  · exact public_bit a inside lim e
  have t := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_lt e)
  have u := available a.1 inside lim
  have z : ¬ k < r (p i).rank := by
    intro l
    have y := Nat.pow_lt_pow_right (a:=2) (by decide) l
    omega
  rw [if_neg z,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (fits _ _ _ _) t),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small a.1 inside lim) t)]

theorem payload (a : Top p g i) (inside : Inside p g n) (lim : used r n ≤ 2^w)
    (lo : k < r (p i).rank) :
    ((answer r p g w) % 2^r (p i).rank).testBit k = flags p g (p i).rank k := by
  simp [Nat.testBit_mod_two_pow,all_bits a inside lim,lo]

theorem belongs (a : Top p g i) (inside : Inside p g n) (lim : used r n ≤ 2^w) :
    Owns r (p i).rank (answer r p g w) := by
  let z := (p i).rank
  have e : answer r p g w / 2^r z = base r z / 2^r z := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,all_bits a inside lim]
    exact if_neg (by unfold z; omega)
  have h := Nat.div_add_mod (answer r p g w) (2^r z)
  rw [e,Nat.mul_div_cancel' (Alphabet.aligned r _)] at h
  have l := Nat.mod_lt (answer r p g w) (Nat.two_pow_pos (r z))
  change base r z ≤ _ ∧ _ < base r z + 2^r z
  omega

theorem decode (a : Top p g i) (inside : Inside p g n) (lim : used r n ≤ 2^w) :
    Owns r x (answer r p g w) ↔ x = (p i).rank := by
  have h := belongs a inside lim
  unfold Owns at *
  rcases Nat.lt_trichotomy x (p i).rank with lt|e|gt
  · have z := disjoint r lt; omega
  · subst x; simp [h]
  · have z := disjoint r gt; omega

end Pinwheel.Collective.Priority
