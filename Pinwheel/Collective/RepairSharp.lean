import Pinwheel.Collective.RepairParts

/-! Sharp bounds for any two incomparable periods and nonnegative integer budgets. -/
namespace Pinwheel.Collective.Repair

open Cycle Stages Cadence

variable {k d g L x y z A B J a b i j m n r α β : Nat} {u w v : List Bool}

theorem Weights.attain (h : Weights k d g L α β) (sep : Apart k d) (order : b ≤ a) :
    ∃ w : List Bool, loss k w = a ∧ loss d w = b ∧ loss L w = worst g L α a b ∧
      w.count false = worst g L α a b ∧ w.length = priceLength d g L a b := by
  obtain ⟨w,s,size⟩ := h.frames sep b ((a-b)/g)
  obtain ⟨one,two,both,num,len⟩ := h.remain sep (Nat.mod_lt (a-b) h.base.1)
  refine ⟨w ++ lastPart d ((a-b)%g),?_,?_,?_,?_,?_⟩
  · rw [s.aPrice.price h.left,one]
    have := Nat.div_add_mod (a-b) g
    omega
  · rw [s.bPrice.price h.right,two,Nat.add_zero]
  · rw [s.joint.price h.base.2,both,worst]
  · rw [List.count_append,s.count,num,worst]
  rw [List.length_append,size,len,priceLength]

/-- No word, however long, exceeds this bound. A shortest-in-grants example
    spends both entire allowances, and its physical input length is specified. -/
theorem Apart.sharp (sep : Apart k d) (order : b ≤ a) :
    ∃ α β, Weights k d (k.gcd d) (k.lcm d) α β ∧
      (∀ w, loss k w ≤ a → loss d w ≤ b → loss (k.lcm d) w ≤ worst (k.gcd d) (k.lcm d) α a b) ∧
      (∃ w : List Bool, loss k w = a ∧ loss d w = b ∧
        loss (k.lcm d) w = worst (k.gcd d) (k.lcm d) α a b ∧
        w.count false = worst (k.gcd d) (k.lcm d) α a b ∧
        w.length = priceLength d (k.gcd d) (k.lcm d) a b) := by
  obtain ⟨α,β,h⟩ := sep.weights
  exact ⟨α,β,h,h.upper order,h.attain sep order⟩

theorem Apart.unit (sep : Apart k d) :
    (∀ w, loss k w ≤ 1 → loss d w ≤ 1 → loss (k.lcm d) w ≤ k.lcm d + 1) ∧
    ∃ w : List Bool, loss k w = 1 ∧ loss d w = 1 ∧ loss (k.lcm d) w = k.lcm d + 1 ∧
      w.count false = k.lcm d + 1 ∧ w.length = 2 * k.lcm d := by
  obtain ⟨_,_,_,bound,exampleWord⟩ := sep.sharp (Nat.le_refl 1)
  simpa [worst,priceLength] using And.intro bound exampleWord

end Pinwheel.Collective.Repair
