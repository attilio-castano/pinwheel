import Pinwheel.Collective.HistogramPulse

/-! A block shorter than or equal to the stride contains at most one usable tick. -/
namespace Pinwheel.Collective.Blocks

open Cycle

variable {p d q i j k m n r s t : Nat} {u v w : List Bool} {b : Bool}

def First (w : List Bool) (q i : Nat) :=
  q ≤ i ∧ w[i]? = some true ∧ ∀ t, q ≤ t → t < i → w[t]? ≠ some true

theorem earliest (hit : w[j]? = some true) (lo : q ≤ j) :
    ∃ i, i ≤ j ∧ First w q i := by
  induction j using Nat.strongRecOn
  rename_i j ih
  by_cases some : ∃ t, q ≤ t ∧ t < j ∧ w[t]? = Option.some true
  · obtain ⟨t,a,b,c⟩ := some
    obtain ⟨i,d,h⟩ := ih t b c a
    exact ⟨i,by omega,h⟩
  exact ⟨j,Nat.le_refl _,lo,hit,fun t a b c => some ⟨t,a,b,c⟩⟩

theorem First.unique (l : First w q i) (h : First w q j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact False.elim (h.2.2 i l.1 lt l.2.1)
  · exact eq
  exact False.elim (l.2.2 j h.1 gt h.2.1)

theorem First.inside (l : First w q i) : i < w.length := by
  exact List.getElem?_eq_some_iff.mp l.2.1 |>.choose

theorem quiet (p : Nat) (silent : ∀ t, q ≤ t → t < w.length → w[t]? ≠ some true) :
    hits p q w = 0 ∧ act p w q = q-w.length := by
  induction w generalizing q
  · simp [hits]
  rename_i b w ih
  have no : (q == 0 && b) = false := by
    cases q
    · have := silent 0 (by decide) (by simp)
      simpa using this
    simp
  have rest := ih (q := q-1) (fun t lo hi => silent (t+1) (by omega) (by simpa using hi))
  rw [hits,cons,tick,no]
  simp [rest,Nat.sub_sub,Nat.add_comm]

theorem busy (p : Nat) (lo : w.length ≤ q) :
    hits p q w = 0 ∧ act p w q = q-w.length := by
  exact quiet p (fun _ _ _ => by omega)

theorem First.pay (l : First w q i) (fit : w.length ≤ p) :
    hits p q w = 1 ∧ act p w q = p+i-w.length := by
  induction w generalizing q i
  · have := l.inside
    simp at this
  rename_i b w ih
  rw [List.length_cons] at fit ⊢
  cases i
  · have qz := l.1
    have bz : b = true := Option.some.inj l.2.1
    rw [Nat.eq_zero_of_le_zero qz,bz,hits,cons]
    have rest := busy p (by omega : w.length ≤ p-1)
    simp [tick,rest,Nat.sub_sub,Nat.add_comm]
  rename_i i
  have lo := l.1
  have tail : First w (q-1) i := ⟨by omega,l.2.1,fun t a h => l.2.2 (t+1) (by omega) (by omega)⟩
  have no : (q == 0 && b) = false := by
    cases q
    · have := l.2.2 0 (by decide) (by omega)
      simpa using this
    simp
  have rest := ih tail (by omega)
  rw [hits,cons,tick,no]
  simp [rest] <;> omega

end Pinwheel.Collective.Blocks
