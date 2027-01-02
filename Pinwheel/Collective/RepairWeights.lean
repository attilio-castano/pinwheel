import Pinwheel.Collective.RepairStep

/-! A correction for incompatible residues makes the bound tight at unequal budgets. -/
namespace Pinwheel.Collective.Repair

open Cycle Stages Cadence

variable {k d g L x y z A B J a b i j m n r α β : Nat} {u w v : List Bool}

/-- Two incomparable periods, their gcd and lcm and a positive pair of prices.
    The gcd-scaled left price is a whole-frame code length. -/
structure Weights (k d g L α β : Nat) : Prop where
  left : 0 < k
  right : 0 < d
  l : L = k.lcm d
  h : g = k.gcd d
  pos : 0 < α
  small : g*α < L
  total : α+β = L+1
  kd : d ∣ g*α
  dk : k ∣ g*β

def penalty (α g A B : Nat) := (α-1)*((A-B)%g)

def Bound (g α β A B J : Nat) := J + penalty α g A B ≤ α*A + β*B

theorem Weights.base (h : Weights k d g L α β) : 0 < g ∧ 0 < L := by
  rw [h.l,h.h]
  exact ⟨Nat.gcd_pos_of_pos_left _ h.left,Nat.lcm_pos h.left h.right⟩

theorem Weights.slack (h : Weights k d g L α β) :
    (α-1)*(g-1) + 1 ≤ β := by
  have eq : (α-1+1)*(g-1+1) = g*α := by
    have := h.pos
    have := h.base.1
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega),Nat.mul_comm]
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at eq
  have := h.total
  have := h.small
  omega

theorem Weights.moreA (h : Weights k d g L α β) (ok : Bound g α β A B J) :
    Bound g α β (A+1) B (J+1) := by
  have lt : (A+1-B)%g ≤ (A-B)%g + 1 := by
    by_cases le : B ≤ A
    · rw [show A+1-B = A-B+1 by omega,← Nat.mod_add_mod]
      exact Nat.mod_le _ _
    rw [show A+1-B = 0 by omega,Nat.zero_mod]
    omega
  have := Nat.mul_le_mul_left (α-1) lt
  rw [Nat.mul_succ] at this
  have := h.pos
  unfold Bound penalty at *
  rw [Nat.mul_succ]
  omega

theorem Weights.moreB (h : Weights k d g L α β) (ok : Bound g α β A B J) :
    Bound g α β A (B+1) (J+1) := by
  have lim := Nat.mod_lt (A-(B+1)) h.base.1
  have := Nat.mul_le_mul_left (α-1) (show (A-(B+1))%g ≤ g-1 by omega)
  have := h.slack
  unfold Bound penalty at *
  rw [Nat.mul_succ β]
  omega

theorem Weights.compatible (h : Weights k d g L α β) (a : k ∣ n+A) (b : d ∣ n+B) :
    penalty α g A B = 0 ∧ L ∣ n+(α*A+β*B) := by
  have u := Nat.dvd_trans (Nat.gcd_dvd_left k d) a
  have v := Nat.dvd_trans (Nat.gcd_dvd_right k d) b
  rw [← h.h] at u v
  have eq := Nat.dvd_sub u v
  rw [Nat.add_sub_add_left] at eq
  refine ⟨by rw [penalty,Nat.mod_eq_zero_of_dvd eq,Nat.mul_zero],?_⟩
  have x : k ∣ β*(n+B) := by
    rw [Nat.mul_comm]
    exact Nat.dvd_trans h.dk (Nat.mul_dvd_mul_right v _)
  have y : d ∣ α*(n+A) := by
    rw [Nat.mul_comm]
    exact Nat.dvd_trans h.kd (Nat.mul_dvd_mul_right u _)
  have total : L ∣ α*(n+A)+β*(n+B) := by
    rw [h.l,Nat.lcm_dvd_iff]
    exact ⟨Nat.dvd_add (Nat.dvd_mul_left_of_dvd a _) x,
      Nat.dvd_add y (Nat.dvd_mul_left_of_dvd b _)⟩
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right L n)).mpr
  rw [Nat.mul_add,Nat.mul_add β, Nat.add_add_add_comm,← Nat.add_mul,h.total,Nat.add_mul,Nat.one_mul] at total
  rw [Nat.add_comm _ (L*n),← Nat.add_assoc]
  exact total

end Pinwheel.Collective.Repair
