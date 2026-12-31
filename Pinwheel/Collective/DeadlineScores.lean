import Pinwheel.Collective.DeadlineServe

/-! A triangle of feasible label ranges lets a single earliest marker carry maximum deficiency. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}

def score (A : Nat) (b : Nat → Nat) (i q : Nat) := (4*(A+i))*q - b i

def Ordered (A m : Nat) (b : Nat → Nat) (g : Nat) := ∀ i j u v,
  i ≤ m → j ≤ m → u ≤ i → v ≤ j → v < u → score A b j v + g ≤ score A b i u

structure Gaps (A m : Nat) (b : Nat → Nat) (g : Nat) : Prop where
  positive : 0 < g
  first : ∀ i, 0 < i → i ≤ m → b i+g ≤ 4*(A+i)
  gap : ∀ i j, 0 < i → i < j → j ≤ m → 4*(j-i)*i+b i+g ≤ 4*(A+j)+b j

theorem Gaps.order (h : Gaps A m b g) : Ordered A m b g := by
  intro i j u v hi hj ui _ less
  have pos := h.first i (by omega) hi
  have le := Nat.mul_le_mul_left (4*(A+i)) (show v+1 ≤ u by omega)
  rw [Nat.mul_succ] at le
  unfold score
  have floor : 4*(A+i) ≤ 4*(A+i)*u := Nat.le_mul_of_pos_right _ (by omega)
  by_cases rate : j ≤ i
  · have := Nat.mul_le_mul_right v (show 4*(A+j) ≤ 4*(A+i) by omega)
    omega
  have gap := h.gap i j (by omega) (by omega) hj
  have use := Nat.mul_le_mul_left (4*(j-i)) (show v+1 ≤ i by omega)
  rw [Nat.mul_succ] at use
  have expansion : 4*(A+j)*v = 4*(A+i)*v + 4*(j-i)*v := by rw [← Nat.add_mul]; congr 1; omega
  omega

theorem gaps (h : Ordered A m b g) (positive : 0 < g) : Gaps A m b g := by
  refine ⟨positive,?_,?_⟩
  · intro i lo hi
    have e := h i 0 1 0 hi (by omega) lo (by omega) (by omega)
    simp [score] at e
    omega
  intro i j lo lt hi
  have s := h i j i (i-1) (by omega) hi (Nat.le_refl _) (by omega) (by omega)
  have eq : 4*(A+j)*(i-1) + 4*(A+j) = 4*(A+i)*i + 4*(j-i)*i := by
    rw [← Nat.mul_succ,← Nat.add_mul,show (i-1).succ = i by omega,show 4*(A+i)+4*(j-i)=4*(A+j) by omega]
  unfold score at s
  omega

theorem Gaps.different (h : Gaps A m b g) (hi : i ≤ m) (hj : j ≤ m)
    (ui : u ≤ i) (vj : v ≤ j) (x : score A b i u < score A b j v + g)
    (y : score A b j v < score A b i u + g) : u = v := by
  rcases Nat.lt_trichotomy u v with less|same|more
  · have := h.order j i v u hj hi vj ui less
    omega
  · exact same
  have := h.order i j u v hi hj ui vj more
  omega

end Pinwheel.Collective.Deadline
