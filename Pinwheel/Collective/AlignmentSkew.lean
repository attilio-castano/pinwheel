import Pinwheel.Collective.AlignmentRows

/-! Every one-row link needs time for the first distinct pulse to propagate. -/
namespace Pinwheel.Collective.Alignment

open Cycle

variable {B : Grid} {m n i j t k s : Nat} {b d a : Bool}
variable {w v : Worker} {level : Bool}

theorem Worker.elapsed (w : Worker) (b d a s k) :
    w.q b d a (s+k) = w.q b d a s - k ∨
      w.profile.stride ≤ w.q b d a (s+k) + k ∧ w.q b d a s < k := by
  induction k
  · exact .inl rfl
  rename_i k ih; rw [← Nat.add_assoc,Worker.q]; unfold tick; split
  · rename_i hit; simp at hit; omega
  omega

theorem Worker.latency (w : Worker) (b d a s) (early : k < w.profile.hi.val+2) :
    w.send b d a (s+k) = w.profile.releases (w.q b d a s - k) := by
  have := w.elapsed b d a s k
  unfold Worker.send
  rcases this with eq | hi
  · rw [eq]
  unfold Profile.releases; rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  unfold Profile.stride at hi; omega

theorem Fits.latency (h : Implements w) (link : Fits w w k) (ok : Trimmed w) :
    w.profile.hi.val+2 ≤ k := by
  apply Nat.le_of_not_gt; intro small
  have agree : ∀ n, n ≤ w.span → ∀ s, s < n → w.above false s = w.above true s := by
    intro n; induction n
    · intros; omega
    rename_i n ih; intro time s le
    by_cases lt : s < n
    · exact ih (by omega) _ lt
    have eq : s = n := by omega
    subst s; apply Classical.byContradiction; intro diff
    have rd := link.tap ok time diff
    have l := rd false false true; have r := rd false true true
    have shared := Implements.persist n 0 (b := false) (d := false) (a := true) (x := true)
      (y := true) (fun i _ u => ih (by omega) i u) rfl (by omega)
    rw [w.latency _ _ _ _ small,shared] at l; rw [w.latency _ _ _ _ small] at r
    cases high : (w.above true n == w.high) <;> simp [high,down] at l r <;> simp_all
  obtain ⟨s,lt,bad⟩ := h.different; exact bad (agree _ (Nat.le_refl _) _ lt)

end Pinwheel.Collective.Alignment
