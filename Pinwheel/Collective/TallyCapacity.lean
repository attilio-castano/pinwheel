import Pinwheel.Collective.TallyPrograms

/-! Sharp laws for all data widths and for a single finite TX. -/
namespace Pinwheel.Collective.Tally

open Histogram

variable {n g d : Int} {w : List (Bool × Bool)} {m k i : Nat}

def Possible (width : Nat) (g : Int) := ∃ w, w.length+1 = width ∧ Good w g

theorem even (size : 3 ≤ m) :
    Possible (2*m) g ↔ g < (m : Int)*(m-1) := by
  constructor
  · rintro ⟨w,len,ok⟩
    exact ok.short (by omega) (by omega)
  intro lt
  obtain ⟨len,x,y⟩ := shortFees size
  refine ⟨short m,len,twoBills.mpr ?_⟩
  rw [x,y]
  exact shortWins (by omega) lt

theorem odd (h : Least m k) : Possible (2*m+1) g ↔ g < (m : Int)*m-k := by
  constructor
  · rintro ⟨w,len,ok⟩
    exact ok.long h (by omega)
  intro lt
  have := h.lo
  have := h.hi
  obtain ⟨len,x,y⟩ := longFees (by omega : 1 ≤ k) (by omega : k ≤ m)
  refine ⟨long m k,by omega,twoBills.mpr ?_⟩
  rw [x,y]
  exact h.longWins lt

theorem thirtyTwo : Least 32 3 := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · intro t big l r
    have dv := Int.dvd_sub (Int.dvd_mul_of_dvd_right (b := 11) r) l
    have low := Int.le_of_dvd (by decide) dv
    omega
  intro t big cop
  apply Classical.byContradiction
  intro no
  have : t = 2 := by omega
  subst t
  exact cop 2 (by decide) (by decide) (by decide)

theorem onlyWidth (size : 992 < m) (fits : k*m ≤ 65535) (success : Possible k m) :
    k = 65 ∧ m ≤ 1008 := by
  obtain ⟨w,len,ok⟩ := success
  have lo : 65 ≤ k := by
    apply Classical.byContradiction
    intro no
    have := ok.short (by decide : (3 : Int) ≤ 32) (by omega)
    omega
  have hi : k ≤ 65 := by
    apply Classical.byContradiction
    intro no
    have := Nat.mul_le_mul (by omega : 66 ≤ k) size
    omega
  have := Nat.mul_le_mul_right m lo
  omega

theorem tx (m : Nat) : (∃ k, k*m ≤ 65535 ∧ Possible k m) ↔ m ≤ 1008 := by
  constructor
  · rintro ⟨k,fit,ok⟩
    by_cases big : 992 < m
    · exact (onlyWidth big fit ok).2
    omega
  intro le
  refine ⟨65,by omega,?_⟩
  apply (odd (m := 32) (k := 3) thirtyTwo).mpr
  omega

end Pinwheel.Collective.Tally
