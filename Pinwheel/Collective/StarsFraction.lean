import Pinwheel.Collective.StarsRanks

/-! The empty first position can become any of the u colors. Transfer the
remaining color mass using log concavity. Work with integers throughout. -/
namespace Pinwheel.Collective.Stars

variable {u p q r s x y z a : Nat}

theorem bridge (h : 0 < x) (shape : z*y ≤ x*x) (l : p*y ≤ q*x)
    (b : r*x ≤ s*z) (all : u*p ≤ s) :
    r*y+u*p*x ≤ s*x+u*q*z := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le all
  have e := Nat.mul_le_mul_right y b
  rw [Nat.add_mul,Nat.add_mul] at e
  have f := Nat.mul_le_mul_left (u*z) l
  have g := Nat.mul_le_mul_left a shape
  apply Nat.le_of_mul_le_mul_left _ h
  rw [Nat.add_mul,Nat.mul_add x,Nat.mul_add x (_+_),Nat.mul_add x _ (a*x)]
  simp only [Nat.mul_comm,Nat.mul_left_comm] at e f g ⊢
  omega

theorem merge (h : 0 < x) (shape : z*y ≤ x*x) (l : p*y ≤ q*x)
    (b : r*x ≤ s*z) (all : u*p ≤ s) :
    (p+r)*(y+u*x) ≤ (q+s)*(x+u*z) := by
  have a := bridge h shape l b all
  have c := Nat.mul_le_mul_left u b
  simp only [Nat.add_mul,Nat.mul_add]
  simp only [Nat.mul_comm,Nat.mul_left_comm] at a c l ⊢
  omega

end Pinwheel.Collective.Stars
