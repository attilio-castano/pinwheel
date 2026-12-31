import Pinwheel.Collective.StagesBooking

/-! The full schedule works for a rectangular calendar with no per-task windows. -/
namespace Pinwheel.Collective.Stages

variable {k q r i j m n : Nat} {u w : List Bool} {ws : List (List Bool)} {b : Bool}

variable {A : Nat → Nat → Prop} {g : Nat → Nat}

/-- Strictly increasing dates in [0,F+k−1). No per-task windows are imposed. -/
structure Dates (A : Nat → Nat → Prop) (k F : Nat) (g : Nat → Nat) : Prop where
  fits : ∀ i, i < k → A i (g i)
  bound : ∀ i, i < k → g i < F+k-1
  order : ∀ i, i+1 < k → g i < g (i+1)

def Trim (A : Nat → Nat → Prop) (ws : List (List Bool)) (k : Nat) :=
  ∀ i j, i < k → j < ws.length → (Allowed ws i j ↔ A i (i+j))

theorem Dates.spread (h : Dates A k m g) (lo : i ≤ j) (hi : j < k) :
    g i + (j-i) ≤ g j := by
  induction j
  · simp [Nat.eq_zero_of_le_zero lo]
  rename_i j ih
  rcases Nat.eq_or_lt_of_le lo with eq|lt
  · simp [eq]
  have := ih (by omega) (by omega)
  have := h.order j hi
  omega

theorem Dates.window (h : Dates A k m g) (lo : i < k) : i ≤ g i ∧ g i < i+m := by
  have := h.spread (Nat.zero_le _) lo
  have := h.spread (i := i) (j := k-1) (by omega) (by omega)
  have := h.bound (k-1) (by omega)
  omega

theorem Dates.book (h : Dates A k ws.length g) (map : Trim A ws k) :
    Booking ws 0 k (fun i => g i-i) := by
  refine ⟨Nat.zero_le _,?_,?_⟩
  · intro i _ hi
    have := h.window hi
    apply (map i _ hi (by omega)).mpr
    rw [Nat.add_sub_of_le this.1]
    exact h.fits i hi
  intro i j _ lt hi
  have := h.spread (Nat.le_of_lt lt) hi
  omega

theorem Booking.calendar {f : Nat → Nat} (h : Booking ws 0 k f) (map : Trim A ws k) :
    Dates A k ws.length (fun i => i+f i) := by
  have small (i : Nat) (hi : i < k) : f i < ws.length := by
    obtain ⟨_,eq,_⟩ := h.free i (Nat.zero_le _) hi
    exact (List.getElem?_eq_some_iff.mp eq).choose
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact (map i _ hi (small i hi)).mp (h.free _ (Nat.zero_le _) hi)
  · intro i hi
    have := small i hi
    omega
  intro i hi
  have := h.order i (i+1) (Nat.zero_le _) (by omega) hi
  omega

theorem Uniform.all (grid : Uniform k ws) (map : Trim A ws k) :
    (∃ g, Dates A k ws.length g) ↔ run ws 0 = k := by
  constructor
  · rintro ⟨g,h⟩
    exact Nat.le_antisymm (grid.range (Nat.zero_le _)).2 ((h.book map).upper grid (Nat.zero_le _))
  intro eq
  obtain ⟨f,h⟩ := grid.realize (Nat.zero_le _)
  rw [eq] at h
  exact ⟨_,h.calendar map⟩

end Pinwheel.Collective.Stages
