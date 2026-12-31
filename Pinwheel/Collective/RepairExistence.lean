import Pinwheel.Collective.RepairUpper
import Pinwheel.Collective.TallyRead

/-! Bézout supplies the least nonnegative length for a block losing a gcd at one observer. -/
namespace Pinwheel.Collective.Repair

open Cycle Stages Cadence

variable {k d g L x y z A B J a b i j m n r α β : Nat} {u w v : List Bool}

structure Apart (k d : Nat) : Prop where
  one : ¬ k ∣ d
  two : ¬ d ∣ k

theorem Apart.flip (h : Apart k d) : Apart d k := by
  exact ⟨h.two,h.one⟩

theorem Apart.size (h : Apart k d) : 1 < k ∧ k < k.lcm d ∧ k.gcd d < k := by
  have pos : 0 < k := Nat.pos_of_ne_zero (fun z => h.two (z.symm ▸ Nat.dvd_zero d))
  have pos' : 0 < d := Nat.pos_of_ne_zero (fun z => h.one (z.symm ▸ Nat.dvd_zero k))
  have lo : k ≤ k.lcm d := Nat.le_of_dvd (Nat.lcm_pos pos pos') (Nat.dvd_lcm_left _ _)
  have hi : k.gcd d ≤ k := Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _)
  refine ⟨?_,Nat.lt_of_le_of_ne lo ?_,Nat.lt_of_le_of_ne hi ?_⟩
  · have ne : k ≠ 1 := fun eq => h.one (by rw [eq]; exact Nat.one_dvd _)
    omega
  · intro eq
    exact h.two (eq.symm ▸ Nat.dvd_lcm_right k d)
  intro eq
  exact h.one (eq ▸ Nat.gcd_dvd_right k d)

theorem residue (pos : 0 < L) (l : k ∣ L) (r : d ∣ L) :
    ∃ e, e < L ∧ d ∣ e ∧ k ∣ (k.gcd d)+L-e := by
  obtain ⟨x,y,f⟩ := Tally.bezout k d
  let z := y*d
  have low := Int.emod_nonneg z (show (L : Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos z (show 0 < (L : Int) by omega)
  let e := (z%L).toNat
  have eq : (e : Int) = z-L*(z/L) := by rw [← Int.emod_def]; unfold e; omega
  refine ⟨e,by unfold e; omega,Int.natCast_dvd_natCast.mp ?_,Int.natCast_dvd_natCast.mp ?_⟩
  · rw [eq]
    exact Int.dvd_sub (Int.dvd_mul_left _ _) (Int.dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr r))
  have atMost : e ≤ (k.gcd d)+L := by unfold e; omega
  rw [Int.ofNat_sub atMost,Int.natCast_add,eq]
  have mult := Int.natCast_dvd_natCast.mpr l
  have eq' : ↑(k.gcd d) + (L : Int) - (z-L*(z/L)) = x*k + L + L*(z/L) := by unfold z; omega
  rw [eq']
  exact Int.dvd_add (Int.dvd_add (Int.dvd_mul_left _ _) mult) (Int.dvd_mul_of_dvd_left mult)

theorem Apart.weights (h : Apart k d) : ∃ α β, Weights k d (k.gcd d) (k.lcm d) α β := by
  have lp : 0 < k := by have := h.size; omega
  have rp : 0 < d := by have := h.flip.size; omega
  have pos := Nat.gcd_pos_of_pos_left d lp
  have div := Nat.dvd_lcm_left k d
  obtain ⟨e,lt,left,right⟩ := residue (Nat.lcm_pos lp rp) div (Nat.dvd_lcm_right k d)
  obtain ⟨α,rfl⟩ := Nat.dvd_trans (Nat.gcd_dvd_right k d) left
  have cost : 0 < α := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [show α = 0 by omega,Nat.mul_zero,Nat.sub_zero] at right
    exact h.one (Nat.dvd_trans ((Nat.dvd_add_iff_left div).mpr right) (Nat.gcd_dvd_right _ _))
  have le := Nat.le_mul_of_pos_left α pos
  let β := k.lcm d+1-α
  have total : α+β = k.lcm d+1 := by unfold β; omega
  refine ⟨α,β,lp,rp,rfl,rfl,cost,lt,total,left,?_⟩
  have eq : k.gcd d*β = (k.gcd d-1)*k.lcm d+(k.gcd d+k.lcm d-k.gcd d*α) := by
    have a := congrArg (fun j => k.gcd d*j) total
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at a
    rw [Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left (k.lcm d) pos
    omega
  rw [eq]
  exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd div _) right

end Pinwheel.Collective.Repair
