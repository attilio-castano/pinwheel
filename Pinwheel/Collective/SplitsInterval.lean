import Pinwheel.Collective.SplitsBook

/-! The highest separating bit occurs once between any two distinct sorted labels. -/
namespace Pinwheel.Collective.Splits

open Radix

variable {f : Book} {w n k r i j p q : Nat} {d : Nat → Nat}

def Displays (f : Book) (w n : Nat) (d : Nat → Nat) :=
  ∀ i, i < n → Cut f w i (i+1) (d i)

structure Peak (d : Nat → Nat) (i j p : Nat) : Prop where
  lo : i ≤ p
  hi : p < j
  wins : ∀ q, i ≤ q → q < j → q ≠ p → d q < d p

def Ranked (d : Nat → Nat) (n : Nat) :=
  ∀ i j, i < j → j ≤ n → ∃ p, Peak d i j p

theorem Cut.earlier (a : Cut f w i j p) (b : Cut f w j k q) (h : q < p) :
    Cut f w i k p := by
  refine ⟨a.fits,fun r lo hi => (a.high r lo hi).trans (b.high r (by omega) hi),a.left,?_⟩
  rw [← b.high p h a.fits,a.right]

theorem Cut.later (a : Cut f w i j p) (b : Cut f w j k q) (h : p < q) :
    Cut f w i k q := by
  refine ⟨b.fits,fun r lo hi => (a.high r (by omega) hi).trans (b.high r lo hi),?_,b.right⟩
  rw [a.high q h b.fits,b.left]

theorem Cut.distinct (a : Cut f w i j p) (b : Cut f w j k q) : p ≠ q := by
  intro e
  subst q
  have c := a.right
  rw [b.left] at c
  contradiction

theorem Peak.only (a : Peak d i j p) (b : Peak d i j q) : p = q := by
  by_cases h : p = q
  · exact h
  have x := a.wins q b.lo b.hi (Ne.symm h)
  have y := b.wins p a.lo a.hi h
  omega

theorem Displays.interval (h : Displays f w n d) (lt : i < j) (le : j ≤ n) :
    ∃ p, Peak d i j p ∧ Cut f w i j (d p) := by
  induction j
  · omega
  rename_i j ih
  have b := h j (by omega)
  by_cases e : i = j
  · subst j
    exact ⟨i,⟨Nat.le_refl _,by omega,by intro q lo hi ne; omega⟩,b⟩
  obtain ⟨p,a,c⟩ := ih (by omega) (by omega)
  have ne := c.distinct b
  rcases Nat.lt_or_gt_of_ne ne with l|l
  · refine ⟨j,⟨by omega,by omega,?_⟩,c.later b l⟩
    intro q lo hi neq
    by_cases eq : q = p
    · exact eq ▸ l
    · exact Nat.lt_trans (a.wins q lo (by omega) eq) l
  · refine ⟨p,⟨a.lo,Nat.lt_succ_of_lt a.hi,?_⟩,c.earlier b l⟩
    intro q lo hi neq
    by_cases eq : q = j
    · exact eq ▸ l
    · exact a.wins q lo (by omega) neq

theorem Displays.ranked (h : Displays f w n d) : Ranked d n := by
  intro i j lt le
  obtain ⟨p,a,_⟩ := h.interval lt le
  exact ⟨p,a⟩

theorem Displays.query (h : Displays f w n d) (a : Peak d i j p) (le : j ≤ n) :
    score (send f w) i < score (send f w) j ∧ width (send f w) i j = d p + 1 := by
  obtain ⟨q,b,c⟩ := h.interval (Nat.lt_of_le_of_lt a.lo a.hi) le
  rw [a.only b]
  exact exact_cut.mp c

end Pinwheel.Collective.Splits
