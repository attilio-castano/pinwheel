import Pinwheel.Collective.OddForms

/-! The selected linear form on XYZ is the parity of the new
terms. Only the coordinate checks and 2 by 2 identities are finite. -/
namespace Pinwheel.Collective.Interaction.Odd

open Triangle

variable {m x y z : M} {r : Nat}

theorem symmetric : ∀ a b : M, pair a b = pair b a := by
  decide +kernel

theorem slide (a b c : M) : pair (mul a b) c = pair a (mul b c) := by
  rw [symmetric a]
  exact rotate _ _ _

theorem act (m a x : M) : dot (mul m a) x = dot a (mul (transpose m) x) := by
  rw [dot, composition, slide]
  rfl

theorem focus (m x y z : M) : dot m (mul (mul x y) z) = dot (middleForm m x z) y := by
  unfold dot middleForm
  rw [composition, composition, twice, twice, slide z, symmetric z, ← slide]
  rw [assoc]

theorem one (x y z : M) (t : Triple) (l : List Triple) :
    total (t::l) x y z = (test x y z t ^^ total l x y z) := by
  rw [total, List.countP_cons]
  cases test x y z t <;> simp [odd_next, total]

theorem coords : ∀ y, dot 1 y = y[0] ∧ dot 2 y = y[1] ∧ dot 4 y = y[2] ∧ dot 8 y = y[3] := by
  decide +kernel

theorem low (small : m ∉ gl) (x y z : M) :
    total (four m) x y z = dot m (mul (mul x y) z) := by
  rw [focus, factor m small, coefficient]
  obtain ⟨a, b, c, d⟩ := coords y
  simp only [four, one, test, a, b, c, d, show total [] x y z = false from rfl,
    Bool.xor_false, Bool.xor_assoc]

theorem high (m x y z : M) (base : ∀ a b c, total basic a b c = tri a b c) :
    total (seven m) x y z = dot m (mul (mul x y) z) := by
  have eq : total (seven m) x y z = total basic (mul (transpose m) x) y z := by
    simp only [total, seven, List.countP_map]
    apply congrArg odd
    apply List.countP_congr
    intro t _
    simp [test, act]
  rw [eq, base, tri, slide, slide, ← assoc]
  rfl

def slot (j : Fin 7) := basic[j.val]'(j.isLt)

theorem labels : ∀ a i, atBit (cycle 0 a) i = dot (slot i).1 a ∧
    atBit (cycle 1 a) i = dot (slot i).2.1 a ∧ atBit (cycle 2 a) i = dot (slot i).2.2 a := by
  decide +kernel

theorem base (a b c : M) : total basic a b c = tri a b c := by
  rw [← (check a b c).2.2.1, joint, population,
    show basic = (List.finRange 7).map slot by decide +kernel, total, List.countP_map]
  apply congrArg odd
  apply List.countP_congr
  intro j _
  simp only [Function.comp_apply, test, intersectionBit, Bool.and_eq_true,
    (labels a j).1, (labels b j).2.1, (labels c j).2.2, and_assoc]

theorem identity (m x y z : M) : total (expand m) x y z = dot m (mul (mul x y) z) := by
  rw [expand]
  split
  · exact high m x y z base
  exact low (by assumption) x y z

end Pinwheel.Collective.Interaction.Odd
