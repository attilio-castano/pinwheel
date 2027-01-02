import Pinwheel.Collective.Fuel

/-! A charged interval has a predictable exit phase. A later
interval can start after a small carry has run down. -/
namespace Pinwheel.Collective.Histogram

open Cycle

variable {p q t l r w i j k n m : Nat} {b : Bool} {u v : List Bool}

def pulse (t l r : Nat) := off l ++ on (r-l) ++ off (t-r)

@[simp] theorem skip (p q n : Nat) : hits p q (off n) = 0 := by
  induction n generalizing q
  · rfl
  rename_i n ih
  rw [off,List.replicate_succ,hits]
  change _ + hits p (tick p q false) (off n) = _
  simp [ih]

theorem continuous (pos : q < p) (n : Nat) :
    hits p q (on n) * p + q = n + act p (on n) q := by
  induction n generalizing q
  · simp [hits,on]
  rename_i n ih
  have exactFee : (q == 0 && true).toNat*p + q = 1 + tick p q true := by
    cases q <;> simp [tick] <;> omega
  have next := ih (closed [true] pos)
  rw [on,List.replicate_succ,hits,cons,Nat.add_mul]
  change hits p (tick p q true) (on n) * p + tick p q true = n + act p (on n) (tick p q true) at next
  unfold on at next
  omega

theorem charge4 (lo : 4*k < n+4) (hi : n ≤ 4*k) :
    hits 4 0 (on n) = k ∧ act 4 (on n) 0 = 4*k-n := by
  have eq := continuous (p := 4) (q := 0) (by decide) n
  have small := closed (on n) (show 0 < 4 by decide)
  omega

theorem paid (early : q ≤ l) (rise : l ≤ r) (fall : r ≤ t)
    (lo : l+4*k < r+4) (hi : r ≤ l+4*k) :
    hits 4 q (pulse t l r) = k ∧ act 4 (pulse t l r) q = l+4*k-t := by
  obtain ⟨cnt,tail⟩ := charge4 (k := k) (n := r-l) (by omega) (by omega)
  simp only [pulse,hits_append,append,skip,wait,Nat.sub_eq_zero_of_le early,cnt,tail]
  omega

theorem duration (a : l ≤ r) (b : r ≤ t) : (pulse t l r).length = t := by
  simp [pulse,on,off]
  omega

end Pinwheel.Collective.Histogram
