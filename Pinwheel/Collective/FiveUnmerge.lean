import Pinwheel.Collective.FiveSplit

/-! Choose the output names on each row. All rows can now use the
same physical merge, even the rows that need no identification. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback

variable {n m : Nat} {x : SetOf n} {u v : Op}
variable {f g : Four} {a b : Digit} {i j : Fin 4}

open Transform (exchange collapse)

def align (a b : Digit) : Op := exchange (exchange b 0 a) 4 ∘ exchange b 0
def restore (a b : Digit) : Op := exchange b 0 ∘ exchange (exchange b 0 a) 4

theorem wiring (ne : a ≠ b) :
    Function.LeftInverse (restore a b) (align a b) ∧
    Function.LeftInverse (align a b) (restore a b) ∧
    ∀ i, restore a b (merge (align a b i)) = collapse a b i := by
  revert a b
  unfold Function.LeftInverse
  decide +kernel

theorem unused (no : a ∉ image f) (i : Fin 4) : f i ≠ a := by
  exact fun e => no (occurs.mpr ⟨i,e⟩)

theorem splitOne (bound : 4 ≤ rank f + (m+1)) :
    ∃ (g : Four) (a b : Digit), a ≠ b ∧ collapse a b ∘ g = f ∧ 4 ≤ rank g + m := by
  obtain ⟨a,fresh⟩ := spare f
  by_cases repeatAt : ∃ i j, i ≠ j ∧ f i = f j
  · obtain ⟨i,j,ne,eq⟩ := repeatAt
    refine ⟨separate f i a,a,f i,Ne.symm (unused fresh i),?_,?_⟩
    · funext k
      by_cases h : k = i
      · simp [separate,h,collapse]
      simp [separate,h,collapse,unused fresh k]
    have := gains ne eq fresh
    omega
  have injective : Function.Injective f := by
    intro i j eq
    exact Classical.byContradiction (fun ne => repeatAt ⟨i,j,ne,eq⟩)
  refine ⟨f,a,f 0,Ne.symm (unused fresh 0),?_,by rw [rankOfInjection injective]; omega⟩
  funext i
  simp [collapse,unused fresh i]

theorem predecessor (bound : 4 ≤ rank f + (m+1)) :
    ∃ (g : Four) (v : Op), Function.Injective v ∧ v ∘ merge ∘ g = f ∧ 4 ≤ rank g + m := by
  obtain ⟨g,a,b,diff,eq,size⟩ := splitOne bound
  obtain ⟨left,right,update⟩ := wiring diff
  refine ⟨align a b ∘ g,restore a b,right.injective,?_,?_⟩
  · exact (show restore a b ∘ merge ∘ (align a b ∘ g) = collapse a b ∘ g from
      funext fun i => update (g i)).trans eq
  rwa [rankPerm left.injective]

end Pinwheel.Collective.Five
