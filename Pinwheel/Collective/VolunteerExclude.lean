import Pinwheel.Collective.VolunteerBounds

/-! Use balancing on the unpinned rows. Only a few small kernel comparisons
are needed even for arbitrarily long schedules. -/
namespace Pinwheel.Collective.Volunteer

open Stars Subscription

variable {u r k d a b c n m s t : Nat} {w xs ys : List Nat} {x y z : Name}
  {l : Family} {f : Name → Bool} {alt : Name → Name} {j : Int}
  {rs ts : List (Row n)} {p q : Arc}

theorem row_test : ∀ r : Fin 9, r.val ≠ 5 → capacity (design 25 r.val) ≤ 360 := by
  decide +kernel

theorem one_test : ∀ a : Fin 12, a.val ≠ 2 → a.val ≠ 3 → a.val ≠ 4 →
    capacity (a.val :: evenRows 4 (15-a.val)) ≤ 360 := by
  decide +kernel

theorem two_tests : ∀ b : Fin 11, b.val ≠ 3 → b.val ≠ 4 →
    capacity (2 :: b.val :: evenRows 3 (13-b.val)) ≤ 360 := by
  decide +kernel

end Pinwheel.Collective.Volunteer
