import Pinwheel.Collective.SplitsInterval

/-! At level k keep a one after a k split until the next higher split. -/
namespace Pinwheel.Collective.Splits

open Radix

variable {f : Book} {w n k r i j p q : Nat} {d : Nat → Nat}

def paint (d : Nat → Nat) (k : Nat) : Nat → Bool
  | 0 => false
  | i+1 => if d i < k then paint d k i else decide (d i = k)

def Fits (d : Nat → Nat) (w n : Nat) := ∀ i, i < n → d i < w

theorem witness (h : paint d k j = true) :
    ∃ i, i < j ∧ d i = k ∧ ∀ p, i < p → p < j → d p < k := by
  induction j
  · simp [paint] at h
  rename_i j ih
  rw [paint] at h
  split at h
  · rename_i e
    obtain ⟨i,lt,a,b⟩ := ih h
    refine ⟨i,by omega,a,?_⟩
    intro p lo hi
    by_cases u : p = j
    · exact u ▸ e
    · exact b p lo (by omega)
  · exact ⟨j,by omega,of_decide_eq_true h,by intro p lo hi; omega⟩

theorem reset_at (a : Ranked d n) (hi : i < n) : paint d (d i) i = false := by
  cases b : paint d (d i) i
  · rfl
  obtain ⟨p,lt,e,h⟩ := witness b
  obtain ⟨q,s⟩ := a p (i+1) (by omega) hi
  have l := s.lo
  have u := s.hi
  by_cases eq : i = q
  · subst q
    have t := s.wins p (Nat.le_refl _) (by omega) (by omega)
    omega
  have t := s.wins i (by omega) (by omega) eq
  by_cases r : p = q
  · subst q; omega
  have z := h q (by omega) (by omega)
  omega

theorem compile (a : Ranked d n) (b : Fits d w n) : Displays (paint d) w n d := by
  intro i hi
  refine ⟨b i hi,?_,reset_at a hi,?_⟩
  · intro r lo _
    rw [paint,if_pos lo]
  · simp [paint]

theorem possible :
    (∃ xs : Contest Nat, xs.length = w ∧
      ∀ i, i < n → score xs i < score xs (i+1) ∧ width xs i (i+1) = d i + 1) ↔
    Ranked d n ∧ Fits d w n := by
  constructor
  · rintro ⟨xs,rfl,h⟩
    have b : Displays (readback xs) xs.length n d := fun i hi => (clock xs).mpr (h i hi)
    exact ⟨b.ranked,fun i hi => (b i hi).fits⟩
  · rintro ⟨a,b⟩
    exact ⟨send (paint d) w,length _ _,fun i hi => exact_cut.mp (compile a b i hi)⟩

theorem least_bit (h : Displays f w n d) (le : i ≤ n) (lt : k < w)
    (one : paint d k i = true) : f k i = true := by
  induction i
  · simp [paint] at one
  rename_i i ih
  have a := h i le
  rw [paint] at one
  split at one
  · rename_i lo
    rw [← a.high _ lo lt]
    exact ih (by omega) one
  · rw [← of_decide_eq_true one]
    exact a.right

theorem monotone {g : Book} (h : ∀ k, k < w → f k i = true → g k i = true) :
    score (send f w) i ≤ score (send g w) i := by
  induction w
  · exact Nat.le_refl 0
  rename_i w ih
  rw [send,send,score_cons,score_cons,length,length]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (ih fun k lo => h k (by omega))
  specialize h w (by omega)
  cases a : f w i <;> cases b : g w i <;> simp [a,b] at h ⊢

theorem least_code (h : Displays f w n d) (le : i ≤ n) :
    score (send (paint d) w) i ≤ score (send f w) i := by
  exact monotone (fun _ lt => least_bit h le lt)

end Pinwheel.Collective.Splits
