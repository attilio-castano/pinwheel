import Pinwheel.Collective.HistogramUnfold
import Pinwheel.Collective.HistogramCalendar

/-! Use every subperiod date as a symbol. The joint pulses lose
δ clocks, fewer than a stride, while their charges stay unchanged. -/
namespace Pinwheel.Collective.Histogram

open Cycle

variable {n p q t r l i k δ : Nat} {x : Slot} {xs : List Slot}

def span (n p : Nat) := p*n+p*n+1

def openA (n p δ i : Nat) (x : Slot) := x.1 && decide (δ ≤ i ∧ i < p*(n+1)+δ)
def openB (n p i : Nat) (x : Slot) := x.2 && decide (p*n ≤ i ∧ i < p*n+p*n)

def cDelay (n p δ : Nat) (x : Slot) :=
  if x.1 then pulse (span n p) δ (if x.2 then p*n else p*(n+1)+δ)
  else off (span n p)

def eDelay (n p δ : Nat) (x : Slot) :=
  if x.2 then pulse (span n p) (if x.1 then p*(n+1)+δ else p*n) (p*n+p*n)
  else off (span n p)

theorem charge (pos : 0 < p) (lo : p*k < n+p) (hi : n ≤ p*k) :
    hits p 0 (on n) = k ∧ act p (on n) 0 = p*k-n := by
  have fee := continuous pos n
  have small := closed (on n) pos
  have lower : k ≤ hits p 0 (on n) := by
    apply Classical.byContradiction
    intro no
    have le := Nat.mul_le_mul_left p (show hits p 0 (on n)+1 ≤ k by omega)
    rw [Nat.mul_succ,Nat.mul_comm p (hits _ _ _)] at le
    omega
  have upper : hits p 0 (on n) ≤ k := by
    apply Classical.byContradiction
    intro no
    have le := Nat.mul_le_mul_left p (show k+1 ≤ hits p 0 (on n) by omega)
    rw [Nat.mul_succ,Nat.mul_comm p (hits _ _ _)] at le
    omega
  have eq := Nat.le_antisymm upper lower
  rw [eq,Nat.mul_comm] at fee
  omega

theorem paidAny (pos : 0 < p) (early : q ≤ l) (rise : l ≤ r) (fall : r ≤ t)
    (lo : l+p*k < r+p) (hi : r ≤ l+p*k) :
    hits p q (pulse t l r) = k ∧ act p (pulse t l r) q = l+p*k-t := by
  obtain ⟨cnt,tail⟩ := charge pos (k := k) (n := r-l) (by omega) (by omega)
  simp only [pulse,hits_append,append,skip,wait,Nat.sub_eq_zero_of_le early,cnt,tail]
  omega

theorem spread (size : 2 ≤ n) (date : δ < p) :
    δ < p*n ∧ p*n ≤ p*(n+1)+δ ∧ p*(n+1)+δ < p*n+p*n := by
  have := Nat.mul_le_mul_left p size
  rw [Nat.mul_two] at this
  rw [Nat.mul_succ]
  omega

theorem cShift (size : 2 ≤ n) (date : δ < p) (x : Slot) :
    (cDelay n p δ x).length = span n p ∧
    (hits p 0 (cDelay n p δ x) : Int) = dot (chargeC n 1) (bin x) ∧
    act p (cDelay n p δ x) 0 = 0 := by
  obtain ⟨a,b,c⟩ := spread size date
  rcases x with ⟨A,B⟩
  cases A
  · cases B <;> simp [cDelay,chargeC,bin,dot,show (off (span n p)).length = span n p by simp [off]]
  unfold cDelay span
  cases B
  · have price := paidAny (p := p) (k := n+1) (l := δ) (q := 0) (r := p*(n+1)+δ)
      (t := p*n+p*n+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp [bin,chargeC,dot,duration (show δ ≤ p*(n+1)+δ by omega)
      (show p*(n+1)+δ ≤ p*n+p*n+1 by omega),price.1,price.2] <;> omega
  have price := paidAny (p := p) (k := n) (l := δ) (q := 0) (r := p*n)
    (t := p*n+p*n+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp [bin,chargeC,dot,duration (show δ ≤ p*n by omega) (show p*n ≤ p*n+p*n+1 by omega),
    price.1,price.2] <;> omega

theorem eShift (size : 2 ≤ n) (date : δ < p) (x : Slot) (ready : q ≤ p*n) :
    (eDelay n p δ x).length = span n p ∧
    (hits p q (eDelay n p δ x) : Int) = dot (chargeE n 1) (bin x) ∧
    act p (eDelay n p δ x) q ≤ δ := by
  obtain ⟨a,b,c⟩ := spread size date
  rcases x with ⟨A,B⟩
  cases B
  · cases A <;> simp [eDelay,chargeE,bin,dot,show (off (span n p)).length = span n p
      by simp [off]] <;> unfold span <;> omega
  unfold eDelay span
  cases A
  · have price := paidAny (p := p) (k := n) (l := p*n) (q := q) (r := p*n+p*n)
      (t := p*n+p*n+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp [bin,chargeE,dot,duration (show p*n ≤ p*n+p*n by omega)
      (show p*n+p*n ≤ p*n+p*n+1 by omega),price.1,price.2] <;> omega
  have diff : p*(n-1)+p = p*n := by rw [← Nat.mul_succ, show (n-1).succ = n by omega]
  have plus : p*(n+1) = p*n+p := Nat.mul_succ p n
  have price := paidAny (p := p) (k := n-1) (l := p*(n+1)+δ) (q := q) (r := p*n+p*n)
    (t := p*n+p*n+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp [bin,chargeE,dot,duration (show p*(n+1)+δ ≤ p*n+p*n by omega)
    (show p*n+p*n ≤ p*n+p*n+1 by omega),price.1,price.2] <;> omega

theorem cInput (size : 2 ≤ n) (date : δ < p) (x : Slot) (hi : i < span n p) :
    (cDelay n p δ x)[i]? = some (openA n p δ i x && !openB n p i x) := by
  obtain ⟨a,b,c⟩ := spread size date
  have len : p*n+p*n ≤ span n p := by unfold span; omega
  unfold cDelay
  split
  · rw [active (by split <;> omega) (by split <;> omega) hi]
    rename_i yes
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    cases other : x.2 <;> simp [openA,openB,yes,other] <;> omega
  rename_i no
  simp [off,hi,openA,openB,no]

theorem eInput (size : 2 ≤ n) (date : δ < p) (x : Slot) (hi : i < span n p) :
    (eDelay n p δ x)[i]? = some (openB n p i x && !openA n p δ i x) := by
  obtain ⟨a,b,c⟩ := spread size date
  have len : p*n+p*n ≤ span n p := by unfold span; omega
  unfold eDelay
  split
  · rw [active (by split <;> omega) len hi]
    rename_i yes
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    cases other : x.1 <;> simp [openA,openB,yes,other] <;> omega
  rename_i no
  simp [off,hi,openA,openB,no]

end Pinwheel.Collective.Histogram
