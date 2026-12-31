import Pinwheel.Collective.RoundsDigits

/-! Each partial observation can be represented by the first sender to pull each position low. -/
namespace Pinwheel.Collective.Rounds

variable {m q n r t i j k v b : Nat}
variable {p u w s : Nat} {x y : Row} {a a' : Offers}

open Compatibility

def grid (m t : Nat) (f : Fin (t+1) → Row) (id : Fin ((t+1)^m)) : Offers :=
  fun i j => if hj : j < m then f (digits t m id ⟨j,hj⟩) i else 0

variable {ask : Poll b} {f : Fin (t+1) → Row}

theorem panels (ordered : ∀ d, Rising p n (f d)) (id : Fin ((t+1)^m)) :
    Ordered m p n (grid m t f id) := by
  intro j hj
  simp only [grid,dif_pos hj]
  exact ordered _

theorem chain (tree : Solves q (Parity m q) 1 k (Domain m q n)) (extra : p < q)
    (family : Paths p n (t+1)) : (t+1)^m ≤ (p+1)^k := by
  obtain ⟨b,le,ask,ok⟩ := once tree
  obtain ⟨f,ordered,distinguish⟩ := family
  let book := grid m t f
  let F : Fin ((t+1)^m) → Fin b → Fin (p+1) :=
    fun id s => ⟨age ask (book id) s p,Nat.lt_succ_of_le (age_le _ _ _ _)⟩
  refine Nat.le_trans (bitCost F ?_) (Nat.pow_le_pow_right (Nat.succ_pos _) le)
  intro i j eq
  have same (s : Fin b) : age ask (book i) s p = age ask (book j) s p := congrArg Fin.val (congrFun eq s)
  apply digits_injective t m
  funext l
  apply distinguish
  intro a ha
  have left := ok.compare (panels ordered i) (panels ordered j) extra same ha l.isLt
  have right := ok.compare (panels ordered j) (panels ordered i) extra (fun s => (same s).symm) ha l.isLt
  simpa only [grid,dif_pos l.isLt] using Nat.le_antisymm right left

theorem staircase (tree : Solves q (Parity m q) 1 k (Domain m q n)) (extra : p < q)
    (size : 0 < n) : (span p n)^m ≤ (p+1)^k := by
  have pos : 1 ≤ span p n := positive size
  have table := paths p n
  cases h : span p n
  · omega
  rw [h] at table
  exact chain tree extra table

def spread (p u : Nat) (id : Fin ((u+1)^p)) : Row :=
  fun i => if hi : i < p then (u+1)*i + (digits u p id ⟨i,hi⟩).val else 0

theorem bands (width : (u+1)*p ≤ n) : Paths p n ((u+1)^p) := by
  have cut (id : Fin ((u+1)^p)) (i : Nat) (hi : i < p) :
      (u+1)*i ≤ spread p u id i ∧ spread p u id i < (u+1)*(i+1) := by
    simp only [spread,dif_pos hi,Nat.mul_succ]
    exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (Fin.isLt _) _⟩
  refine ⟨spread p u,fun id => ⟨?_,?_⟩,?_⟩
  · intro i hi
    exact Nat.lt_of_lt_of_le (cut id i hi).2 (Nat.le_trans (Nat.mul_le_mul_left _ hi) width)
  · intro i j le hj
    by_cases eq : i=j
    · subst i
      exact Nat.le_refl _
    exact Nat.le_trans (Nat.le_of_lt (cut id i (by omega)).2)
      (Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (cut id j hj).1)
  intro d e same
  apply digits_injective u p
  funext i
  apply Fin.ext
  simpa [spread,i.isLt] using same i i.isLt

theorem bandCost (tree : Solves q (Parity m q) 1 k (Domain m q n)) (extra : p < q)
    (total : w*p ≤ n) (pos : 0 < w) : w^(p*m) ≤ (p+1)^k := by
  cases w
  · omega
  rename_i w
  rw [Nat.pow_mul]
  have posPow : 0 < (w+1)^p := Nat.one_le_pow _ _ (Nat.succ_pos w)
  have table := bands total
  cases h : (w+1)^p
  · omega
  rw [h] at table
  exact chain tree extra table

set_option exponentiation.threshold 1024 in
theorem twoWords (tree : Solves 512 (Parity 2 512) 1 k (Domain 2 512 (2^48))) :
    4429 ≤ k := by
  have h := bandCost (w := 2^39) (p := 511) tree (by decide) (by decide) (by decide)
  change (2^39)^(511*2) ≤ (2^9)^k at h
  rw [← Nat.pow_mul,← Nat.pow_mul] at h
  have := (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp h
  omega

end Pinwheel.Collective.Rounds
