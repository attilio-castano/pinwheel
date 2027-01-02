import Pinwheel.Collective.RectangleMean

/-! A lower bound directly in terms of offer count and time. Count a repeated speaker in each group. -/
namespace Pinwheel.Collective.Rectangle

variable {n m a b c d k p N X T : Nat} {xs ys : List Nat} {ls : List (List Box)}

def offers (ls : List (List Box)) := (ls.map List.length).sum

def entries (ls : List (List Box)) := ls.map fun l => 3+6*l.length

theorem population : (entries ls).sum = 3*ls.length+6*offers ls := by
  induction ls
  · simp [entries,offers]
  rename_i l ls ih
  unfold entries offers at ih ⊢
  simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
  omega

theorem prices : ((entries ls).prod : Int) = 3^ls.length * complexity ls := by
  induction ls
  · simp [entries,complexity]
  rename_i l ls ih
  unfold entries at ih ⊢
  simp only [List.map_cons,List.prod_cons,List.length_cons,complexity,factor,Int.natCast_mul,
    Int.natCast_add,ih,Int.pow_succ]
  grind

theorem product (e : Correct n ls) : 2^n ≤ (entries ls).prod := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_pow,prices]
  exact bound e

theorem time (e : Correct n ls) (z : ls.length = m) (p : 0 < m) :
    m^m*2^n ≤ (3*m+6*offers ls)^m := by
  have l : (entries ls).length = m := (List.length_map ..).trans z
  have v : 0 < (entries ls).sum := by rw [population,z]; omega
  have u := amgm l v
  rw [population,z] at u
  exact Nat.le_trans (Nat.mul_le_mul_left _ (product e)) u

end Pinwheel.Collective.Rectangle
