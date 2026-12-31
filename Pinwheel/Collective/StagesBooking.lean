import Pinwheel.Collective.StagesRow

/-! The phase is an exact optimizer for weakly ordered frame assignments. -/
namespace Pinwheel.Collective.Stages

variable {k q r i j m n : Nat} {u w : List Bool} {ws : List (List Bool)} {b : Bool}

def Allowed (ws : List (List Bool)) (i j : Nat) : Prop :=
  ∃ w, ws[j]? = some w ∧ w[i]? = some false

structure Booking (ws : List (List Bool)) (q r : Nat) (f : Nat → Nat) : Prop where
  le : q ≤ r
  free : ∀ i, q ≤ i → i < r → Allowed ws i (f i)
  order : ∀ i j, q ≤ i → i < j → j < r → f i ≤ f j

def Fits (ws : List (List Bool)) (q r : Nat) := ∃ f, Booking ws q r f

variable {f : Nat → Nat}

theorem Booking.truncate (h : Booking ws q r f) (lo : q ≤ i) (hi : i ≤ r) :
    Booking ws q i f := by
  exact ⟨lo,fun j a b => h.free j a (Nat.lt_of_lt_of_le b hi),
    fun a b ha hab hb => h.order a b ha hab (Nat.lt_of_lt_of_le hb hi)⟩

theorem Uniform.realize (h : Uniform k ws) (hq : q ≤ k) : Fits ws q (run ws q) := by
  induction ws generalizing q
  · rw [run]
    exact ⟨fun _ => 0,Nat.le_refl _,fun _ _ _ => by omega,fun _ _ _ _ _ => by omega⟩
  rename_i w ws ih
  have small := cap (w := w) (q := q) (by rw [h.head]; exact hq)
  obtain ⟨f,rest⟩ := ih h.tail (by rw [h.head] at small; exact small)
  refine ⟨fun i => if i < advance w q then 0 else f i+1,(h.range hq).1,?_,?_⟩
  · intro i lo hi
    split
    · exact ⟨w,rfl,free lo (by assumption)⟩
    exact (rest.free i (by omega) hi).imp (fun _ a => a)
  intro i j lo lt hi
  split
  · exact Nat.zero_le _
  split
  · omega
  exact Nat.succ_le_succ (rest.order i j (by omega) lt hi)

theorem Booking.ceiling (h : Booking ws q r f) (grid : Uniform k ws) (hq : q ≤ k) :
    r ≤ k := by
  apply Nat.le_of_not_lt
  intro hk
  obtain ⟨u,hu,hk'⟩ := h.free k hq hk
  have eq := grid u (List.mem_iff_getElem?.mpr ⟨_,hu⟩)
  have := (List.getElem?_eq_some_iff.mp hk').choose
  omega

theorem Booking.pass (h : Booking (w::ws) q r f) (later : advance w q < r)
    (stop : advance w q < w.length) : Booking ws (advance w q) r (fun i => f i-1) := by
  have lo := next w q
  have skip : 0 < f (advance w q) := by
    obtain ⟨u,hu,hu'⟩ := h.free _ lo later
    cases eq : f (advance w q)
    · rw [eq] at hu
      have := Option.some.inj (show some w = some u from hu)
      rw [← this,blocked stop] at hu'
      contradiction
    omega
  refine ⟨Nat.le_of_lt later,?_,?_⟩
  · intro i a b
    have step : f (advance w q) ≤ f i := by
      rcases Nat.eq_or_lt_of_le a with eq|lt
      · simp [eq]
      exact h.order _ _ lo lt b
    obtain ⟨u,hu,hu'⟩ := h.free i (by omega) b
    refine ⟨u,?_,hu'⟩
    change (w::ws)[f i-1+1]? = some u
    rwa [Nat.sub_add_cancel (by omega)]
  intro i j a b c
  exact Nat.sub_le_sub_right (h.order i j (by omega) b c) 1

theorem Booking.upper (h : Booking ws q r f) (grid : Uniform k ws) (hq : q ≤ k) :
    r ≤ run ws q := by
  induction ws generalizing q f
  · rw [run]
    apply Nat.le_of_not_lt
    intro gt
    obtain ⟨u,a,_⟩ := h.free _ (Nat.le_refl _) gt
    simp at a
  rename_i w ws ih
  have bound := h.ceiling grid hq
  have step := cap (w := w) (q := q) (by rw [grid.head]; exact hq)
  rw [grid.head] at step
  rw [run]
  rcases Nat.lt_or_ge (advance w q) r with more|le
  · exact ih (h.pass more (by rw [grid.head]; omega)) grid.tail step
  exact Nat.le_trans le (grid.tail.range step).1

theorem Uniform.optimal (grid : Uniform k ws) (lo : q ≤ r) (hq : q ≤ k) :
    Fits ws q r ↔ r ≤ run ws q := by
  constructor
  · rintro ⟨f,h⟩
    exact h.upper grid hq
  intro hi
  obtain ⟨f,h⟩ := grid.realize hq
  exact ⟨f,h.truncate lo hi⟩

end Pinwheel.Collective.Stages
