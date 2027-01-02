import Pinwheel.Collective.DeadlineTies

/-! Actual calendar collisions force a bound on count-only and labeled clocks, at any origins. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}
variable {c : Clocks A m}

/-- Distinct increasing rates measured in four-clock units, bounded by D.
    The converse only needs these inequalities. -/
def Range (c : Clocks A m) (D : Nat) := ∀ i j, 0 < i → i < j → j ≤ m →
  c.rate i+4*(j-i) ≤ c.rate j ∧ c.rate j ≤ 4*D

theorem cancel (lo : 0 < i) (lt : i < j)
    (left : x+g ≤ y+t*(j-i+1)) (right : y+t*(j-1)+s ≤ x+q) :
    t*i + (g+s) ≤ q + 2*t := by
  have first : t*(j-1)+t = t*j := by rw [← Nat.mul_succ,show (j-1).succ=j by omega]
  have second : t*(j-i)+t*i = t*j := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  rw [Nat.mul_succ] at left
  omega

theorem Counts.bound (ok : Counts c g) (pos : 0 < g) (rates : Range c D)
    (lo : 0 < i) (lt : i < j) (hi : j≤m) : 4*(j-i)*i+2*g ≤ 8*D := by
  obtain ⟨different,high⟩ := rates _ _ lo lt hi
  have budget := cancel lo lt (ok.left pos lo lt hi) (ok.right pos lo lt hi)
  have use := Nat.mul_le_mul_right i different
  rw [Nat.add_mul] at use
  omega

theorem Labels.bound (ok : Labels c g) (count : Counts c g) (pos : 0 < g) (rates : Range c D)
    (lo : 0 < i) (lt : i < j) (hi : j≤m) : 4*(j-i)*(i-1)+(j-i+1)*g ≤ 4*D := by
  obtain ⟨different,high⟩ := rates _ _ lo lt hi
  have budget := cancel lo lt (count.left pos lo lt hi) (ok.chain pos lo (Nat.le_of_lt lt) hi)
  have use := Nat.mul_le_mul_right (i-1) different
  rw [Nat.add_mul] at use
  have eq : c.rate j*i = c.rate j*(i-1)+c.rate j := by
    rw [← Nat.mul_succ,show (i-1).succ=i by omega]
  rw [Nat.succ_mul (j-i) g]
  omega

end Pinwheel.Collective.Deadline
