import Pinwheel.Collective.AlphabetLevel

/-! The first forced one excludes a full payload's worth of short answers across the two blocks. -/
namespace Pinwheel.Collective.Anchor

open Alphabet

variable {q b x y z k i j n m p t : Nat}

def goal (q x : Nat) := up (x+1) q + q

structure Short (x b k y : Nat) : Prop where
  zero : x.testBit k = false
  one : y.testBit k = true
  more : x < y
  small : y+1 < goal (2^b) x

/-- Store words in the old quotient with bit k cleared. Words in the
new quotient keep their actual low bits. -/
def pack (x b k y : Nat) :=
  if y / 2^b = x / 2^b then (y % 2^b) ^^^ 2^k else y % 2^b

theorem target (x : Nat) (pos : 0 < q) : goal q x = (x / q + 2) * q := by
  unfold goal up
  rw [show x+1+q-1 = x+q by omega,Nat.add_div_right _ pos,Nat.succ_mul (x/q+1)]

theorem Short.low (h : Short x b k y) (old : y / 2^b = x / 2^b) : k < b := by
  by_cases e : b ≤ k
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le e
    have a := h.one
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.pow_add,← Nat.div_div_eq_div_mul,old] at a
    have c := h.zero
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.pow_add,← Nat.div_div_eq_div_mul] at c
    rw [c] at a
    contradiction
  · omega

theorem Short.second (h : Short x b k y) (no : y / 2^b ≠ x / 2^b) :
    y / 2^b = x / 2^b + 1 ∧ y % 2^b < 2^b - 1 := by
  have s := h.small
  have e := Nat.two_pow_pos b
  rw [target x e] at s
  have up := (Nat.div_lt_iff_lt_mul e).mpr (Nat.lt_trans (Nat.lt_succ_self y) s)
  have lo := Nat.div_le_div_right (c:=2^b) (Nat.le_of_lt h.more)
  have eq : y / 2^b = x / 2^b+1 := by omega
  refine ⟨eq,?_⟩
  have w := Nat.div_add_mod y (2^b)
  rw [eq,Nat.mul_comm] at w
  rw [Nat.succ_mul (x/2^b+1)] at s
  omega

theorem Short.flipped (h : Short x b k y) (old : y / 2^b = x / 2^b) :
    (pack x b k y).testBit k = false := by
  rw [pack,if_pos old,Nat.testBit_xor,Nat.testBit_two_pow,Nat.testBit_mod_two_pow]
  simp [h.low old,h.one]

theorem Short.fits (h : Short x b k y) : pack x b k y < 2^b - 1 := by
  by_cases old : y / 2^b = x / 2^b
  · have lt := h.low old
    have small : pack x b k y < 2^b := by
      rw [pack,if_pos old]
      exact Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_lt_pow_right (by decide) lt)
    have ne : pack x b k y ≠ 2^b - 1 := by
      intro a
      have w := h.flipped old
      simp [a,Nat.testBit_two_pow_sub_one,lt] at w
    omega
  · rw [pack,if_neg old]
    exact (h.second old).2

end Pinwheel.Collective.Anchor
