import Pinwheel.Collective.VolunteerBounds

/-! Numerical hypotheses for the second-best width distribution.
Only count individual directed edges, never families of participants. -/
namespace Pinwheel.Collective.Volunteer

open Stars Subscription

variable {u r k d a b c n m s t : Nat} {w xs ys : List Nat} {x y z : Name}
  {l : Family} {f : Name → Bool} {alt : Name → Name} {j : Int}
  {rs ts : List (Row n)} {p q : Arc}

theorem max_nine : ∀ x ∈ layer target 4, (upper target 4 x).length ≤ 9 := by
  decide +kernel

theorem min_eight : ∀ x ∈ layer target 3, 8 ≤ (lower target 4 x).length := by
  decide +kernel

end Pinwheel.Collective.Volunteer
