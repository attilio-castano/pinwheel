import Pinwheel.Collective.TriangleReduction

/-! A six-term decomposition would have to attain equality in
both counts of a six by six incidence table. At equality an
individual product can be isolated. Isolating it in two different
directions forces a zero factor. -/
namespace Pinwheel.Collective.Triangle

variable {e f g : Side} {a b c : M}

private def total (xs : List α) (n : α → Nat) := (xs.map n).sum

private theorem compare (xs : List α) (n m : α → Nat)
    (le : ∀ x ∈ xs, n x ≤ m x) : total xs n ≤ total xs m ∧
    (total xs m ≤ total xs n → ∀ x ∈ xs, n x = m x) := by
  induction xs
  · simp [total]
  rename_i x xs ih
  have lower := le x (by simp)
  obtain ⟨tail, eq⟩ := ih (fun y hy => le y (List.mem_cons_of_mem x hy))
  have cons (f : α → Nat) : total (x :: xs) f = f x + total xs f := by simp [total]
  rw [cons, cons]
  refine ⟨by omega, ?_⟩
  intro tight y mem
  rcases List.mem_cons.mp mem with rfl | later
  · omega
  exact eq (by omega) y later

private theorem counts (xs : List α) (n : α → Nat) (p : α → Bool) :
    total xs (fun x => n x + if p x then 1 else 0) = total xs n + xs.countP p := by
  induction xs
  · rfl
  rename_i x xs ih
  simp only [total, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
  omega

private theorem transpose (xs : List α) (ys : List β) (p : α → β → Bool) :
    total xs (fun x => ys.countP (p x)) =
    total ys (fun y => xs.countP (fun x => p x y)) := by
  induction xs
  · simp [total, List.map_const', List.sum_replicate_nat]
  rename_i x xs ih
  rw [show ∀ f, total (x::xs) f = f x + total xs f by intro f; simp [total], ih]
  simp only [List.countP_cons, counts]
  exact Nat.add_comm _ _

theorem saturation (h : Code (lift e) f g odd) :
    (∀ x ∈ gl, weight (lift e x) = 4) ∧ ∀ i, support (coeff e i) = 4 := by
  have tr : total gl (fun x => weight (lift e x)) =
      total slots (fun i => support (coeff e i)) := by
    unfold weight
    rw [transpose gl slots (fun x i => bit (lift e x) i)]
    simp only [entries, support]
  obtain ⟨lo, left⟩ := compare gl (fun _ => 4) (fun x => weight (lift e x)) (fun _ ok => h.lit ok)
  obtain ⟨hi, right⟩ := compare slots (fun i => support (coeff e i)) (fun _ => 4) (fun i _ => limit _)
  have eq : total gl (fun _ => 4) = total slots (fun _ => 4) := by decide +kernel
  exact ⟨fun x ok => (left (by omega) x ok).symm, fun i => right (by omega) i (List.mem_finRange _)⟩

private theorem singleton (z : Mask) (i : Slot) :
    parity (single i &&& z) = bit z i := by
  rw [BitVec.and_comm, unitProj]
  split
  · exact (read i).1.trans (by assumption : bit z i = true).symm
  · exact (show parity 0 = false by decide).trans (Bool.eq_false_iff.mpr (by assumption)).symm

theorem isolate (h : Code (lift e) (lift f) (lift g) odd) (i : Slot)
    (ok : a ∈ gl) (hit : pair (coeff e i) a) :
    pair (coeff f i) (mul (adj a) (coeff g i)) := by
  have four := (saturation h).1 a ok
  have lit : bit (lift e a) i := by rw [entries]; exact hit
  obtain ⟨b, eq⟩ := full (h.left ok) four (oneCube i lit)
  have identify : mul a b = coeff g i := by
    apply nondegenerate
    intro z
    change tri a b z = _
    rw [← h]
    change parity (project (lift e a) (lift f) b &&& lift g z) = _
    rw [eq, singleton, entries]
  have on := congrArg (fun x => bit x i) eq
  have active : bit (lift f b) i := by
    have both : (bit (lift e a) i && bit (lift f b) i) = true := by
      simpa [bit, project] using on.trans (read i).2
    exact (Bool.and_eq_true_iff.mp both).2
  rw [← identify, cancelLeft a b ok, ← entries]
  exact active

private theorem symmetric : ∀ a b, pair a b = pair b a := by
  decide +kernel

theorem force (h : Code (lift e) (lift f) (lift g) odd) (i : Slot) :
    coeff e i = adj (mul (coeff g i) (coeff f i)) := by
  apply maximal _ _ ((saturation h).2 i)
  intro x mem lit
  have found := isolate h i mem lit
  rw [symmetric] at found
  change tri (adj x) (coeff g i) (coeff f i) at found
  rw [rotate, tri, through] at found
  exact found

theorem impossible (h : Code (lift e) (lift f) (lift g) odd) : False := by
  have first := force h 0
  have second := force h.shift 0
  have last := (saturation h.shift.shift).2 0
  have size := (saturation h.shift).2 0
  rw [first, collapse _ _ last] at second
  rw [second] at size
  exact (by decide : support (adj 0) ≠ 4) size

/-- No six positions, even with local lookup tables and a shared,
arbitrary Boolean function of the observed total. -/
theorem noSix (h : Code e f g d) : False := by
  obtain ⟨_, parity⟩ := h.parityCode
  exact impossible parity.linearCode

end Pinwheel.Collective.Triangle
