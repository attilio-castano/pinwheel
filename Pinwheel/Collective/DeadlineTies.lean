import Pinwheel.Collective.DeadlineShift

/-! Two schedules can both be short by one while the last tight prefix moves. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}
variable {c : Clocks A m}

theorem Labels.step (ok : Labels c g) (pos : 0 < g) (lo : 0 < i) (lt : i<j) (hi : j≤m) :
    c.p j + c.rate j * (j-1) + g ≤ c.p i + c.rate i * (i-1) := by
  let w := batches A m i j (i-1) (j-i)
  have jpos : 0 < j := by omega
  obtain ⟨a,b⟩ := inputs (A := A) (x := i-1) (y := j-i) lt hi (by omega) jpos hi
  have one : lack A (late A j w) j = 1 := by
    simp [lack,w,later,byDate,lt,jpos]
    omega
  have two : lack A (early A j w) i = 1 := by
    simp [lack,w,sooner,byDate,lo,show ¬j<i by omega,show ¬j≤i by omega]
    omega
  have first : Last (lack A (late A j w)) m j := by
    refine ⟨hi,?_,?_⟩ <;> intro k hk <;> rw [one] <;>
      unfold lack w <;> rw [later,byDate] <;> grind
  have second : Last (lack A (early A j w)) m i := by
    refine ⟨by omega,?_,?_⟩ <;> intro k hk <;> rw [two] <;>
      unfold lack w <;> rw [sooner,byDate] <;> grind
  have div := ok (late A j w) (early A j w) j i a b first second (by omega) (by omega) (by omega)
  have must := Clocks.force pos div (show i ≠ j by omega) (Nat.le_trans (Nat.le_of_lt lt) hi)
  simpa [w,later,byDate,lt,lo,jpos,show ¬j<i by omega,show i-1+(j-i)=j-1 by omega] using must

theorem Labels.chain (ok : Labels c g) (pos : 0 < g) (lo : 0 < i) (lt : i≤j) (hi : j≤m) :
    c.p j + c.rate j * (j-1) + (j-i)*g ≤ c.p i + c.rate i * (i-1) := by
  induction lt
  · simp
  rename_i j ij ih
  have := ih (by omega)
  change i ≤ j at ij
  rw [show j.succ-i = (j-i)+1 by omega,Nat.succ_mul]
  have := ok.step pos (show 0 < j by omega) (Nat.lt_succ_self j) hi
  omega

end Pinwheel.Collective.Deadline
