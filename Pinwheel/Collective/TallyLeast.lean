import Pinwheel.Collective.HistogramCapacity

/-! The arithmetic parameter for an odd number of TX symbols.
A least integer at least two coprime to n gives two cancellations. -/
namespace Pinwheel.Collective.Tally

open Histogram

variable {x y u v w : Four} {a b c d e f i j k l m n p q r s g : Int}

def Cop (a b : Int) := ∀ t : Int, 2 ≤ t → t ∣ a → t ∣ b → False

structure Least (n d : Int) : Prop where
  size : 3 ≤ n
  lo : 2 ≤ d
  hi : d < n
  cop : Cop n d
  first : ∀ t, 2 ≤ t → Cop n t → d ≤ t

theorem Cop.left (cop : Cop a b) (nz : a ≠ 0) (dv : a ∣ b*c) : a ∣ c := by
  have pos := Int.gcd_pos_of_ne_zero_left b nz
  have one : a.gcd b = 1 := by
    apply Classical.byContradiction
    intro no
    exact cop _ (by omega) (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b)
  have ok : Nat.Coprime a.natAbs b.natAbs := one
  rw [← Int.natAbs_dvd_natAbs]
  apply ok.dvd_of_dvd_mul_left
  rwa [← Int.natAbs_mul,Int.natAbs_dvd_natAbs]

theorem copPrev (n : Int) : Cop n (n-1) := by
  intro t big a b
  have dvd : t ∣ 1 := by simpa only [show n-(n-1) = 1 by omega] using Int.dvd_sub a b
  have := Int.le_of_dvd (by decide) dvd
  omega

theorem least (size : 3 ≤ n) : ∃ d, Least n d := by
  suffices ∀ k : Nat, (k : Int) < n → 2 ≤ (k : Int) → Cop n k → ∃ d, Least n d by
    apply this (n-1).toNat (by omega) (by omega)
    rw [Int.toNat_of_nonneg (by omega)]
    exact copPrev n
  intro k
  induction k using Nat.strongRecOn
  rename_i k ih
  intro hi lo ok
  by_cases best : ∀ t, 2 ≤ t → Cop n t → (k : Int) ≤ t
  · exact ⟨k,size,lo,hi,ok,best⟩
  obtain ⟨t,fail⟩ := Classical.not_forall.mp best
  have low : 2 ≤ t := Classical.byContradiction (fun no => fail (fun h => False.elim (no h)))
  have cop : Cop n t := Classical.byContradiction
    (fun no => fail (fun _ h => False.elim (no h)))
  have small : ¬ (k : Int) ≤ t := fun ge => fail (fun _ _ => ge)
  apply ih t.toNat (by omega) (by omega) (by omega)
  rwa [Int.toNat_of_nonneg (by omega)]

theorem Least.prime (h : Least n d) (u : 2 ≤ a) (dv : a ∣ d) : a = d := by
  have rel : Cop n a := fun t big left right => h.cop t big left (Int.dvd_trans right dv)
  have := h.first a u rel
  exact Int.le_antisymm (Int.le_of_dvd (by have := h.lo; omega) dv) this

theorem Least.prev (h : Least n d) : Cop (n-1) (n-d) := by
  intro t big left right
  have td : t ∣ d-1 := by
    rw [show d-1 = (n-1)-(n-d) by omega]
    exact Int.dvd_sub left right
  have cop : Cop n t := fun a ha x y => copPrev n a ha x (Int.dvd_trans y left)
  have := h.first t big cop
  have := Int.le_of_dvd (show 0 < d-1 by have := h.lo; omega) td
  omega

theorem Least.missing (h : Least n d) : ¬ d ∣ n := by
  exact fun dvd => h.cop d h.lo dvd (Int.dvd_refl _)

theorem Least.before (h : Least n d) (small : m < d) (lo : 2 ≤ m)
    (prime : ∀ i, 2 ≤ i → i ∣ m → i = m) : m ∣ n := by
  apply Classical.byContradiction
  intro no
  have rel : Cop n m := by
    intro i hi a b
    exact no ((prime i hi b) ▸ a)
  exact Int.not_le_of_gt small (h.first m lo rel)

end Pinwheel.Collective.Tally
