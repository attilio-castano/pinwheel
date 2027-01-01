import Pinwheel.Collective.FlowPrefixRule

/-! No later pass can restore a free choice lost earlier on a particular
prefix. This condition is necessary and sufficient. -/
namespace Pinwheel.Collective.Flow.Selection

open Admit (Request Graph)

variable {f g : Rule} {x y z : Request} {i j : Nat} {b : Bool}

def Branches (f g : Rule) :=
  ∀ ⦃x y j⦄, Before (g (f x)) (g (f y)) j → g (f x) j ≠ g (f y) j →
    Allows f (f x) j (g (f y) j)

theorem Branches.greedy (c : Branches f g) (p : Greedy f) (r : Greedy g) : Greedy (g ∘ f) := by
  intro x y j h t
  by_cases e : g (f x) j = g (f y) j
  · exact e.trans t.symm
  have m : Allows f (f x) j (x j) := t.symm ▸ c h e
  have l := p.takes m
  exact (r h (l.trans t)).trans l

theorem Greedy.branches (p : Greedy f) (r : Greedy g) (a : Greedy (g ∘ f)) : Branches f g := by
  intro x y j h ne
  let w : Request := fun i => if i == j then g (f y) j else x i
  have k : Before (f w) (f x) j := p.causal (fun i l => by simp [w,Nat.ne_of_lt l])
  have m := r.causal k
  have e : g (f w) j = g (f y) j := by
    have t := @a w y j (m.eq h) (by simp [w])
    simpa [w] using t
  refine ⟨w,k,?_⟩
  have q := @r (f w) (f x) j m
  cases s : f w j <;> cases u : g (f x) j <;> cases v : g (f y) j <;> grind

theorem exact (p : Greedy f) (r : Greedy g) : Greedy (g ∘ f) ↔ Branches f g := by
  exact ⟨p.branches r,fun c => c.greedy p r⟩

end Pinwheel.Collective.Flow.Selection
