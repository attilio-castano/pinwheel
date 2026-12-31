import Pinwheel.Collective.DeadlineClocks

/-! One changed option forces the clock at a given rank to win against all later competitors. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}
variable {c : Clocks A m}

def batches (A m i j x y : Nat) :=
  List.replicate x (A+1) ++ List.replicate y (A+i+1) ++ List.replicate (m-1-x-y) (A+j+1)

theorem byDate (A m i j x y k : Nat) :
    ready (A+k) (batches A m i j x y) =
      (if 0<k then x else 0) + (if i<k then y else 0) + (if j<k then m-1-x-y else 0) := by
  simp only [batches,ready,List.countP_append,List.countP_replicate,decide_eq_true_eq]
  simp only [show A+1 ≤ A+k ↔ 0<k by omega,show A+i+1 ≤ A+k ↔ i<k by omega,
    show A+j+1 ≤ A+k ↔ j<k by omega]

theorem inputs (lt : i<j) (hi : j ≤ m) (budget : x+y < m) (lo : 0 < k) (idx : k ≤ m) :
    Legal A m (late A k (batches A m i j x y)) ∧
    Legal A m (early A k (batches A m i j x y)) := by
  simp [Legal,batches,late,early,List.mem_replicate]
  grind

theorem Counts.left (ok : Counts c g) (pos : 0 < g) (lo : 0 < i) (lt : i<j) (hi : j≤m) :
    c.p i + g ≤ c.p j + c.rate j * (j-i+1) := by
  let w := batches A m i j 0 (j-i)
  obtain ⟨a,b⟩ := inputs (A := A) (x := 0) (y := j-i) lt hi (by omega) lo (by omega)
  have bad : ¬Serve A m (late A i w) (i-1) := by
    intro p
    have := p.necessary i (by omega)
    unfold w at this
    simp [later,byDate,show ¬j<i by omega] at this
    omega
  have good : Serve A m (early A i w) (i-1) := by
    apply Covers.sufficient
    intro k hk
    unfold w
    rw [sooner,byDate]
    grind
  have must := Clocks.force pos (ok _ _ _ a b bad good) (show j ≠ i by omega) hi
  simpa [later,byDate,lt,show ¬j<i by omega] using must

theorem Counts.right (ok : Counts c g) (pos : 0 < g) (lo : 0 < i) (lt : i<j) (hi : j≤m) :
    c.p j + c.rate j * (j-1) + g ≤ c.p i + c.rate i * i := by
  let w := batches A m i j i (j-i-1)
  have jpos : 0 < j := by omega
  obtain ⟨a,b⟩ := inputs (A := A) (x := i) (y := j-i-1) lt hi (by omega) jpos hi
  have bad : ¬Serve A m (late A j w) 0 := by
    intro p
    have := p.necessary j hi
    unfold w at this
    simp [later,byDate,lt,jpos] at this
    omega
  have good : Serve A m (early A j w) 0 := by
    apply Covers.sufficient
    intro k hk
    unfold w
    rw [sooner,byDate]
    grind
  have must := Clocks.force pos (ok _ _ _ a b bad good) (show i ≠ j by omega) (Nat.le_trans (Nat.le_of_lt lt) hi)
  simpa [later,byDate,lt,lo,jpos,show ¬j<i by omega,show i+(j-i-1)=j-1 by omega] using must

end Pinwheel.Collective.Deadline
