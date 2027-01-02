import Pinwheel.Collective.CoincidenceSkip

/-! Convert each effective group factor to a square using its total number of programmed offers. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot)
variable {n k m p : Nat} {x y z : Label} {l r : List Box}
variable {b : Banks} {bs : List Banks}

def units (b : Banks) := if (pairs b).isEmpty then 1 else 3+6*(pairs b).length

theorem stepUnits : (Rectangle.entries (useful (b::bs))).prod =
    units b * (Rectangle.entries (useful bs)).prod := by
  simp only [units,useful,List.map_cons,List.filter_cons]
  cases (pairs b).isEmpty <;> simp [Rectangle.entries]

theorem estimate : 16*units b ≤ (4+5*size b)^2 := by
  unfold units
  split
  · exact Nat.pow_le_pow_left (by omega : 4 ≤ 4+5*size b) 2
  rename_i h
  have c : 0 < (pairs b).length := List.length_pos_iff.mpr (by simpa using h)
  rw [pairs,area] at c ⊢
  have e := Rectangle.twice (a:=b.first.length) (b:=b.last.length)
  have v : 1 ≤ b.first.length + b.last.length := by grind
  unfold size
  grind

theorem weights : 16^bs.length * (Rectangle.entries (useful bs)).prod ≤ (price bs).prod^2 := by
  induction bs
  · exact Nat.le_refl 1
  rename_i b bs ih
  have e := Nat.mul_le_mul (estimate (b:=b)) ih
  rw [stepUnits,List.length_cons,Nat.pow_succ,show price (b::bs) = (4+5*size b)::price bs from rfl,
    List.prod_cons,Nat.mul_pow]
  grind

end Pinwheel.Collective.Coincidence
