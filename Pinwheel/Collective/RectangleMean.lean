import Pinwheel.Collective.RectanglePairs

/-! Pad scaled entries with copies of the sum. This keeps every inequality over natural numbers. -/
namespace Pinwheel.Collective.Rectangle

variable {n m a b c d k p N X T : Nat} {xs ys : List Nat} {ls : List (List Box)}

def pad (xs : List Nat) (m n : Nat) :=
  xs.map (m*·) ++ List.replicate n xs.sum

theorem copies : (List.replicate n a).sum = n*a ∧ (List.replicate n a).prod = a^n := by
  induction n
  · simp
  rename_i n ih
  simp only [List.replicate_succ,List.sum_cons,List.prod_cons,ih.1,ih.2,
    Nat.succ_mul,Nat.pow_succ]
  exact ⟨Nat.add_comm _ _,Nat.mul_comm _ _⟩

theorem scaleList : (xs.map (m*·)).sum = m*xs.sum ∧
    (xs.map (m*·)).prod = m^xs.length * xs.prod := by
  induction xs
  · simp
  rename_i x xs ih
  simp only [List.map_cons,List.length_cons,List.sum_cons,List.prod_cons,ih.1,ih.2,Nat.pow_succ]
  grind

theorem padding (l : xs.length = m) :
    (pad xs m n).length = m+n ∧
    (pad xs m n).sum = (m+n)*xs.sum ∧ (pad xs m n).prod = m^m*xs.prod*xs.sum^n := by
  simp only [pad,List.length_append,List.length_map,l,List.length_replicate,List.sum_append,
    List.prod_append,scaleList.1,scaleList.2,copies.1,copies.2,Nat.add_mul]
  exact ⟨trivial,trivial,trivial⟩

theorem amgm (l : xs.length = m) (p : 0 < xs.sum) : m^m * xs.prod ≤ xs.sum^m := by
  let n := 2^m-m
  have h : m+n = 2^m := by have a := Nat.lt_two_pow_self (n:=m); unfold n; omega
  obtain ⟨a,b,c⟩ := padding (n:=n) l
  have v := powerMean (a.trans h)
  rw [b,c,h,Nat.mul_pow] at v
  have w := Nat.le_of_mul_le_mul_left v (Nat.pow_pos (Nat.pow_pos (by decide)))
  rw [←h,Nat.pow_add] at w
  exact Nat.le_of_mul_le_mul_right w (Nat.pow_pos p)

end Pinwheel.Collective.Rectangle
