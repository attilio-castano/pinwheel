import Pinwheel.Collective.FlowHelp

/-! A 20-command conditional flip found by the three-site phase search.
The test covers all populations, not just the three named roles. -/
namespace Pinwheel.Collective.Flow.Spare

open Screen Four

def short : List (Cmd (Option Role)) :=
  [Q 1,Q 2,Q 2,U,P 1,.wake,R 4,.retire,Q 0,
   Q 2,P 4,.retire,Q 0,
   Q 5,U,P 5,.wake,R 1,.retire,Q 0]

variable {n : Nat} {i j : Fin n}

theorem correct : test short = true := by
  decide +kernel

theorem twenty (e : j ≠ i) : (tape (assisted j i short)).length = 20 ∧
    ∀ x, Moves (List.finRange (n+1)) (enroll (spare x)) (tape (assisted j i short))
      (enroll (spare (controlled j i x))) := by
  exact ⟨size, reuse correct e⟩

end Pinwheel.Collective.Flow.Spare
