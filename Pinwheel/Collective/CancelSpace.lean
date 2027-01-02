import Pinwheel.Collective.CancelNominee

/-! The canonical code spends at most three extra bits per pair under a joint radix encoding. -/
namespace Pinwheel.Collective.Cancel

open Admit (edges)
open Rounds (span fact)
open Duplex (Action)
variable {r t m n : Nat} {ι : Type} {xs : List ι}

theorem spanBound (r n : Nat) : span r n ≤ 2^(r+n) := by
  induction r generalizing n
  · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.one_le_pow _ _ (by decide))
  rename_i r ih
  induction n
  · rw [Rounds.span_zero]
    exact Nat.zero_le _
  rename_i n prev
  rw [Rounds.span_succ]
  apply Nat.le_trans (Nat.add_le_add prev (ih (n+1)))
  rw [show r + 1 + n = r + (n+1) by omega,Nat.succ_add r (n+1),Nat.pow_succ,Nat.mul_two]
  exact Nat.le_refl _

theorem productBound (r n : Nat) (pos : 0 < n) :
    n^edges (r+1) ≤ menus (r+1) * 2^(edges (r+1) + n*r) := by
  induction r
  · simp [edges,menus,fact]
  rename_i r ih
  have row := Nat.le_trans (Rounds.sortCost (r+1) n pos)
    (Nat.mul_le_mul_left _ (spanBound (r+1) n))
  rw [edges,Nat.pow_add,menus]
  apply Nat.le_trans (Nat.mul_le_mul ih row)
  rw [show edges (r+1) + (r+1) + n*(r+1) = edges (r+1) + n*r + (r+1+n) by rw [Nat.mul_succ]; omega]
  simp only [Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

theorem ratio (low : 2 ≤ n) :
    (n-1)^edges n ≤ menus n * 2^(3*edges n-(n-1)) := by
  cases n
  · omega
  rename_i r
  have p := productBound r r (by omega)
  have e := Admit.triangular r
  rw [show 3*edges (r+1) - (r+1-1) = edges (r+1)+r*r by rw [edges]; omega]
  exact p

theorem identifies.gap (nod : xs.Nodup) (len : 2 ≤ xs.length)
    {f : List (Action ι) → Fin m → Fin 2} (d : identifies xs f) :
    (xs.length-1)^edges xs.length ≤ 2^(m + (3*edges xs.length-(xs.length-1))) := by
  rw [Nat.pow_add]
  exact Nat.le_trans (ratio len) (Nat.mul_le_mul_right _ (d.lower nod len))

end Pinwheel.Collective.Cancel
