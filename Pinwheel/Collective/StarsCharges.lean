import Pinwheel.Collective.StarsShadow

/-! Charge for names according to the number of private requirements. Include one
new rank at a time. -/
namespace Pinwheel.Collective.Stars

variable {u v m n a b d : Nat} {i j k : Int} {w xs ys : List Nat}
  {x y z : Name} {l : Family} {p q : Name → Bool} {value : Int → Nat} {M : Nat}

def enrolledAt (l : Family) (k : Int) := l.filter fun x => decide (rank x = k)

def total (value : Int → Nat) (l : Family) := (l.map fun x => value (rank x)).sum

def due (value : Int → Nat) (l : Family) (k : Int) :=
  total value (l.filter fun x => decide (rank x ≤ k))

def Inside (w : List Nat) (l : Family) := ∀ x ∈ l, possible w x

theorem Inside.count (h : Inside w l) (d : l.Nodup) :
    (enrolledAt l k).length ≤ (counted l w k).length := by
  apply (List.Nodup.sublist List.filter_sublist d).length_le_of_subset
  intro x e
  obtain ⟨m,q⟩ := List.mem_filter.mp e
  exact List.mem_filter.mpr ⟨mem_layer.mpr ⟨h x m,of_decide_eq_true q⟩,decide_eq_true m⟩

theorem charges :
    due value l k = due value l (k-1) + value k * (enrolledAt l k).length := by
  induction l
  · simp [due,enrolledAt,total]
  rename_i x l ih
  simp only [due,enrolledAt,total,List.filter_cons] at ih ⊢
  rcases Int.lt_trichotomy (rank x) k with h|h|h
  · simp [show rank x ≤ k by omega,show rank x ≤ k-1 by omega,show rank x ≠ k by omega,ih,
      Nat.add_assoc]
  · simp [h,show ¬ k ≤ k-1 by omega,Nat.mul_succ,ih]
    omega
  simp [show ¬ rank x ≤ k by omega,show ¬ rank x ≤ k-1 by omega,show rank x ≠ k by omega,ih]

theorem Inside.begin (h : Inside w l) : due value l (-1) = 0 := by
  have e : (l.filter fun x => decide (rank x ≤ -1)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x m q
    have := (h x m).rank_bounds
    have := of_decide_eq_true q
    omega
  rw [due,e]
  rfl

theorem Inside.end_at (h : Inside w l) : due value l w.length = total value l := by
  rw [due]
  congr 1
  exact List.filter_eq_self.mpr (fun x e => decide_eq_true (h x e).rank_bounds.2)

theorem additional (h : Inside w l) (d : l.Nodup) (e : value k * number w k ≤ M) :
    value k * (enrolledAt l k).length * number w k ≤ (counted l w k).length * M := by
  rw [Nat.mul_comm (value k),Nat.mul_assoc]
  exact Nat.mul_le_mul (h.count d) e

theorem advance {A B C D E H : Nat} (pos : 0 < A)
    (y : D*A ≤ B*H) (m : B*C ≤ E*A) : D*C ≤ E*H := by
  apply Nat.le_of_mul_le_mul_left _ pos
  have a := Nat.mul_le_mul_right C y
  have b := Nat.mul_le_mul_right H m
  simp only [Nat.mul_comm,Nat.mul_left_comm] at a b ⊢
  omega

end Pinwheel.Collective.Stars
