import Pinwheel.Collective.CatalanCells

/-! Which origins allow a shorter complete frame for the checkpoint alphabet? -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {f g w : Map} {k b i j r s z : Int} {n t : Nat}

variable {q : Int}

theorem allBases (size : 2 ≤ k) (len : k ≤ n) (b : Int) : Ready k b n (even k) := by
  have pos : 0 < k := by omega
  refine ⟨pos,even.unit _,⟨_,(even.calendar pos).waits⟩,?_⟩
  intro q low high
  have enough := (even.enough size).mpr len (b+k-1-q) q low high
  rw [show b+k-1-q+↑n-k+2+2*q = b+n+q+1 by omega] at enough
  exact enough

private theorem seam (size : 2 ≤ k) (odd : k%2 = 1) (short : (n : Int) = k-1)
    (base : b = 0 ∨ b = 1) : Ready k b n (even k) := by
  have pos : 0 < k := by omega
  have count := (even.calendar pos).waits
  refine ⟨pos,even.unit _,⟨_,count⟩,?_⟩
  intro q low high
  unfold Good
  rw [show b+↑n+q+1 = b+q+k by omega,count]
  rw [even.first (by omega : 0 ≤ b+q) (by omega),even.first (by omega) (by omega)]
  omega

theorem shiftOrigin {m : Int} (p : Period k m w) (ready : Ready k b n w) (d : Int) :
    Ready k (b+d*k) n w := by
  exact ⟨ready.positive,ready.unit,ready.repeats,fun q lo hi => (ready.room q lo hi).translate p d⟩

theorem shortBases (size : 2 ≤ k) (odd : k%2 = 1) (short : (n : Int) = k-1)
    (base : b%k = 0 ∨ b%k = 1) : Ready k b n (even k) := by
  have p := (even.calendar (by omega : 0 < k)).waits
  have h := shiftOrigin p (seam size odd short base) (b/k)
  rwa [Int.mul_comm (b/k),Int.emod_add_mul_ediv] at h

private theorem onlySeam (size : 3 ≤ k) (short : (n : Int) = k-1) (lo : 0 ≤ b) (hi : b < k)
    (ready : Ready k b n (even k)) : b = 0 ∨ b = 1 := by
  by_cases small : b < 2
  · omega
  have u := ready.room 0 (by omega) (by omega)
  have v := ready.room 1 (by omega) (by omega)
  have p := (even.calendar ready.positive).waits
  unfold Good at u v
  rw [show b+↑n+0+1 = b+k by omega, show b+k-1-0 = b-1+k by omega,p,p] at u
  rw [show b+↑n+1+1 = b+1+k by omega,show b+k-1-1 = b-2+k by omega,p,p] at v
  rw [even.first lo (by omega),even.first (by omega) (by omega)] at u
  rw [even.first (by omega) (by omega),even.first (by omega) (by omega)] at v
  omega

theorem Ready.length (size : 3 ≤ k) (a : Ready k b n (even k)) :
    k ≤ n ∨ ((n : Int) = k-1 ∧ (b%k = 0 ∨ b%k = 1)) := by
  by_cases long : k ≤ n
  · exact Or.inl long
  have start := a.room 0 (by omega) (by omega)
  unfold Good at start
  have short : (n : Int) = k-1 := by
    by_cases le : b+n+0+1 ≤ b+k-1-0
    · have := a.unit.sorted _ _ le; omega
    omega
  refine Or.inr ⟨short,onlySeam size short (Int.emod_nonneg _ (by omega))
    (Int.emod_lt_of_pos _ a.positive) ?_⟩
  have h := shiftOrigin (even.calendar a.positive).waits a (-(b/k))
  have r := Int.emod_add_mul_ediv b k
  rw [Int.mul_comm k] at r
  rwa [Int.neg_mul,show b+-(b/k*k) = b%k by omega] at h

theorem alignment (size : 3 ≤ k) (odd : k%2 = 1) :
    FrameComplete k b n (even k) ↔ k ≤ n ∨ ((n : Int) = k-1 ∧ (b%k = 0 ∨ b%k = 1)) := by
  rw [criterion (even.calendar (by omega : 0 < k))]
  refine ⟨Ready.length size,?_⟩
  rintro (long|⟨short,base⟩)
  · exact allBases (by omega) long b
  exact shortBases (by omega) odd short base

end Pinwheel.Collective.Catalan
