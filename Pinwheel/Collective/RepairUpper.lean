import Pinwheel.Collective.RepairWeights

/-! A one-step inequality makes the joint price independent of calendar length. -/
namespace Pinwheel.Collective.Repair

open Cycle Stages Cadence

variable {k d g L x y z A B J a b i j m n r α β : Nat} {u w v : List Bool}

def worst (g L α a b : Nat) := (L+1)*b+(g*α)*((a-b)/g)+(a-b)%g

theorem Bound.reduce (ok : Bound g α β A B J) (le : j ≤ J) : Bound g α β A B j := by
  unfold Bound at *
  omega

theorem Weights.next (h : Weights k d g L α β) (n A B J : Nat)
    (ok : Bound g α β A B J) : Bound g α β (step k n A) (step d n B) (step L n J) := by
  have up := (move L n J).2
  by_cases a : k ∣ n+A
  · rw [unchanged.mpr a]
    by_cases b : d ∣ n+B
    · rw [unchanged.mpr b]
      obtain ⟨z,paid⟩ := h.compatible a b
      unfold Bound at *
      rw [z,Nat.add_zero] at ok ⊢
      rcases Nat.lt_or_eq_of_le ok with lt|eq
      · omega
      rw [eq,unchanged.mpr paid]
      exact Nat.le_refl _
    rw [show step d n B = B+1 from if_neg b]
    exact (h.moreB ok).reduce up
  rw [show step k n A = A+1 from if_neg a]
  by_cases b : d ∣ n+B
  · rw [unchanged.mpr b]
    exact (h.moreA ok).reduce up
  rw [show step d n B = B+1 from if_neg b]
  exact (h.moreB (h.moreA ok)).reduce (by omega)

theorem Weights.amplification (h : Weights k d g L α β) (w : List Bool) :
    Bound g α β (loss k w) (loss d w) (loss L w) := by
  apply invariant h.left h.right h.base.2 _ h.next
  simp [Bound,penalty]

theorem Weights.caps (h : Weights k d g L α β) (w : List Bool)
    (one : loss k w ≤ a) (two : loss d w ≤ b) :
    Bound g α β a b (loss L w) := by
  have left : Bound g α β a (loss d w) (loss L w) := by
    induction one
    · exact h.amplification w
    rename_i ih
    exact (h.moreA ih).reduce (by omega)
  induction two
  · exact left
  rename_i ih
  exact (h.moreB ih).reduce (by omega)

theorem Weights.formula (h : Weights k d g L α β) (order : b ≤ a) :
    worst g L α a b + penalty α g a b = α*a+β*b := by
  have eq := Nat.div_add_mod (a-b) g
  have cover : a = b+(g*((a-b)/g)+(a-b)%g) := by omega
  have spare : (a-b)%g + (α-1)*((a-b)%g) = α*((a-b)%g) := by
    rw [Nat.add_comm,← Nat.succ_mul,show (α-1).succ = α by have := h.pos; omega]
  have fill := congrArg (α*·) cover
  simp only [Nat.mul_add] at fill
  rw [worst,penalty,← h.total,Nat.add_mul,Nat.mul_comm g α,Nat.mul_assoc α g]
  omega

theorem Weights.upper (h : Weights k d g L α β) (order : b ≤ a) (w : List Bool)
    (one : loss k w ≤ a) (two : loss d w ≤ b) :
    loss L w ≤ worst g L α a b := by
  have eq := h.formula order
  have limit := h.caps w one two
  unfold Bound at limit
  omega

end Pinwheel.Collective.Repair
