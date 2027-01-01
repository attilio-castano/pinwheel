import Pinwheel.Collective.StarsLevel

/-! Log concavity of every intermediate rank sequence. Keep the two different
indices for the mixed terms of the induction. -/
namespace Pinwheel.Collective.Stars

variable {u v m n a b d : Nat} {i j k : Int} {w xs ys : List Nat}

def Proper (w : List Nat) := ∀ u ∈ w, 0 < u

theorem Proper.parts (z : Proper (u::w)) : 0 < u ∧ Proper w := by
  simpa [Proper] using z

theorem positive (z : Proper w) (lo : 0 ≤ k) (hi : k ≤ (w.length : Int)) : 0 < number w k := by
  induction w generalizing k
  · have : k = 0 := by simp at hi; omega
    simp [number,this]
  rename_i u w ih
  simp only [List.length_cons,Int.natCast_add,Int.natCast_one] at hi
  rw [number]
  by_cases e : k = 0
  · have p := ih z.parts.2 lo (by omega)
    omega
  have p := Nat.mul_pos z.parts.1 (ih (k:=k-1) z.parts.2 (by omega) (by omega))
  omega

theorem product {a b c d e f u : Nat}
    (low : b*f ≤ c*e) (mix : a*f ≤ c*d) (high : a*e ≤ b*d) :
    (b+u*a)*(f+u*e) ≤ (c+u*b)*(e+u*d) := by
  have z := Nat.mul_le_mul_left u mix
  have m := Nat.mul_le_mul_left (u*u) high
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm a u,Nat.mul_left_comm b u,Nat.mul_left_comm c u]
  simp only [Nat.mul_assoc] at m
  omega

theorem shapes (w : List Nat) (e : i ≤ j) :
    number w (i-1) * number w (j+1) ≤ number w i * number w j := by
  induction w generalizing i j
  · simp only [number]
    split <;> split <;> simp_all <;> omega
  rename_i u w ih
  simp only [number,Int.add_sub_cancel]
  apply product (ih e)
  · have y := ih (i:=i-1) (j:=j) (by omega)
    apply Nat.le_trans y
    by_cases z : i = j
    · subst j
      exact Nat.le_of_eq (Nat.mul_comm _ _)
    simpa using ih (i:=i) (j:=j-1) (by omega)
  simpa using ih (i:=i-1) (j:=j-1) (by omega)

end Pinwheel.Collective.Stars
