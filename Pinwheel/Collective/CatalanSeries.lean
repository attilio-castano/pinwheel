import Pinwheel.Collective.CatalanAlignment

/-! Sharp total duration of separately programmable frames carrying the phase without reinitialization. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {f g w : Map} {k b i j r s z : Int} {n t : Nat}

def credit (k b : Int) := if b%k ≤ 1 then b%k+1 else 0

inductive Series (k : Int) : Int → Nat → Nat → Prop
  | nil (b : Int) : Series k b 0 0
  | cons {b : Int} {n d t : Nat} :
      FrameComplete k b n (even k) → Series k (b+n) d t → Series k b (d+1) (n+t)

variable {d : Nat}

theorem credit.range (pos : 0 < k) (b) : 0 ≤ credit k b ∧ credit k b ≤ 2 := by
  have := Int.emod_nonneg b (by omega : k ≠ 0)
  unfold credit; split <;> omega

theorem credit.step (size : 3 ≤ k) (odd : k%2 = 1) (ok : FrameComplete k b n (even k)) :
    k + credit k (b+n) ≤ n + credit k b := by
  have pos : 0 < k := by omega
  have := range pos b
  have := range pos (b+n)
  rcases (alignment size odd).mp ok with long | ⟨short,base⟩
  · by_cases same : (n : Int) = k
    · rw [same]; simp [credit,Int.add_emod_right]
    by_cases extra : (n : Int) = k+1
    · have := residueNext pos b
      rw [show b+↑n = b+1+k by omega]
      unfold credit; rw [Int.add_emod_right]
      split <;> split <;> omega
    omega
  have next := residueNext pos (b+↑n)
  rw [show b+↑n+1 = b+k by omega,Int.add_emod_right] at next
  have := Int.emod_nonneg (b+↑n) (by omega : k ≠ 0)
  unfold credit; split <;> split <;> omega

theorem Series.budget (size : 3 ≤ k) (odd : k%2 = 1) (s : Series k b d t) :
    (d : Int)*k ≤ t + credit k b ∧ (d : Int)*k ≤ t+d := by
  induction s
  · rename_i start; have := credit.range (by omega : 0 < k) start; simp only [Int.natCast_zero,Int.zero_mul]; omega
  rename_i start n d t ok tail ih
  have := credit.step size odd ok
  have := (alignment size odd).mp ok
  rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
  omega

theorem Series.minimum (size : 3 ≤ k) (odd : k%2 = 1) (s : Series k b d t) :
    (d : Int)*k-min 2 (d : Int) ≤ t := by
  have := s.budget size odd
  have := credit.range (by omega : 0 < k) b
  omega

theorem Series.flat (size : 3 ≤ k) (d : Nat) (b : Int) :
    ∃ t : Nat, Series k b d t ∧ ↑t = (d : Int)*k := by
  induction d generalizing b
  · exact ⟨0,.nil _,by simp⟩
  rename_i d ih
  obtain ⟨t,rest,cost⟩ := ih (b+k.toNat)
  have first := allBases (n := k.toNat) (by omega : 2 ≤ k) (by omega) b
  refine ⟨k.toNat+t,.cons first.complete rest,?_⟩
  rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
  omega

theorem Series.attain (size : 3 ≤ k) (odd : k%2 = 1) (d : Nat) :
    ∃ t : Nat, Series k (1-k) d t ∧ ↑t = (d : Int)*k-min 2 (d : Int) := by
  let n := (k-1).toNat
  have short : (n : Int) = k-1 := by unfold n; omega
  have first : FrameComplete k (1-k) n (even k) := by
    apply (alignment size odd).mpr
    exact Or.inr ⟨short,Or.inr (by rw [Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)])⟩
  cases d
  · exact ⟨0,.nil _,by simp; omega⟩
  rename_i d
  cases d
  · exact ⟨n,.cons first (.nil _),by simp; omega⟩
  rename_i d
  have second : FrameComplete k (1-k+n) n (even k) := by
    apply (alignment size odd).mpr
    exact Or.inr ⟨short,Or.inl (by rw [show 1-k+↑n = 0 by omega,Int.zero_emod])⟩
  obtain ⟨t,tail,eq⟩ := flat size d (1-k+n+n)
  refine ⟨n+(n+t),.cons first (.cons second tail),?_⟩
  simp only [Int.natCast_succ,Int.add_mul,Int.one_mul]
  omega

end Pinwheel.Collective.Catalan
