import Pinwheel.Collective.AlphabetTree

/-! Give priority i a naturally aligned block of size 2^r(i). -/
namespace Pinwheel.Collective.Alphabet

variable {i j l m u w x y p q v : Nat} {r : Nat → Nat}
  {t : Mask} {xs : List Mask}

def up (x q : Nat) := (x+q-1) / q * q

def used (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => up (used r i) (2^r i) + 2^r i

def base (r : Nat → Nat) (i : Nat) := up (used r i) (2^r i)

theorem above (x : Nat) (pos : 0 < q) : x ≤ up x q := by
  have a := Nat.mod_add_div (x+q-1) q
  have b := Nat.mod_lt (x+q-1) pos
  rw [up,Nat.mul_comm]
  omega

theorem least (pos : 0 < q) (le : x ≤ y) (dvd : q ∣ y) : up x q ≤ y := by
  obtain ⟨k,rfl⟩ := dvd
  have e : (x+q-1)/q < k+1 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.succ_mul,Nat.mul_comm k]
    omega
  rw [up,Nat.mul_comm q]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ e)

theorem aligned (r : Nat → Nat) (i : Nat) : 2^r i ∣ base r i := by
  exact Nat.dvd_mul_left _ _

theorem used_step (r : Nat → Nat) (i : Nat) : used r (i+1) = base r i + 2^r i := by
  rfl

theorem room (r : Nat → Nat) (i : Nat) : used r i ≤ base r i := by
  exact above _ (Nat.two_pow_pos _)

theorem ordered (r : Nat → Nat) (ij : i ≤ j) : used r i ≤ used r j := by
  induction ij
  · exact Nat.le_refl _
  · rename_i j le ih
    rw [used_step]
    exact Nat.le_trans ih (Nat.le_trans (room r j) (Nat.le_add_right _ _))

theorem disjoint (r : Nat → Nat) (ij : i < j) : base r i + 2^r i ≤ base r j := by
  rw [← used_step]
  exact Nat.le_trans (ordered _ ij) (room _ _)

theorem Tree.fits (tree : Tree r l u w) (le : used r l ≤ x) (align : 2^w ∣ x) :
    used r u ≤ x + 2^w := by
  induction tree generalizing x
  · rename_i i w bound
    have a := least (Nat.two_pow_pos (r i)) le (Nat.dvd_trans (Nat.pow_dvd_pow _ bound) align)
    exact Nat.add_le_add a (Nat.pow_le_pow_right (by decide) bound)
  · rename_i l m u w lo hi left right lhs rhs
    have e : 2^w ∣ x := Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ _)) align
    have a := lhs le e
    have b := rhs a (Nat.dvd_add e (Nat.dvd_refl _))
    rw [Nat.pow_succ]
    omega

theorem bound (h : Stable xs 0 u) (s : Carries xs r 0 u) (pos : 0 < u) :
    used r u ≤ 2^xs.length := by
  have e := (lower h s pos).fits (x:=0) (Nat.le_refl 0) (Nat.dvd_zero _)
  simpa using e

end Pinwheel.Collective.Alphabet
