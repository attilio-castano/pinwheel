import Pinwheel.Collective.StarsOptimum

/-! Apply the compiler to 400 addressees. A mandatory test in every row
costs an extra slot. With optional tests the widths are forced. -/
namespace Pinwheel.Collective.Stars

variable {u v m n a b d : Nat} {i j k : Int} {w xs ys : List Nat} {s t : Nat} {opt : Bool} {rs : List (Row n)} {x : Name}

theorem small : limit true 24 = 297 := by
  decide +kernel

theorem twenty_five : limit true 25 = 405 ∧ limit false 25 = 320 ∧ limit false 26 = 400 := by
  decide +kernel

theorem rows : ∀ r : Fin 9, r.val ≠ 5 → capacity (design 25 r.val) ≤ 378 := by
  decide +kernel

theorem edge_width : ∀ a : Fin 12, a.val ≠ 3 →
    capacity (a.val :: evenRows 4 (15-a.val)) ≤ 378 := by
  decide +kernel

end Pinwheel.Collective.Stars
