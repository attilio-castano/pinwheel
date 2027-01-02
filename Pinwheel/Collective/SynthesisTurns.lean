import Pinwheel.Collective.SynthesisEven

/-! Sharp diameter when the only output adjustment is a whole number of turns. -/
namespace Pinwheel.Collective.Synthesis

variable {f c w : Map} {k r m i j z : Int} {n t : Nat}

def Normal (k : Int) (f : Map) := 0 ≤ f 0 ∧ f 0 < k

variable {d b : Int}

theorem Normal.distance (a : Normal k f) (l : Lift k f) (dist : Distance f d) :
    0 ≤ d ∧ d ≤ 2*k-2 := by
  obtain ⟨lo,hi⟩ := a
  obtain ⟨j,low,high,h⟩ := dist.behind (by omega : 0 < k) l.turn (k-1)
  have := l.order j (0+k) (by omega)
  rw [l.turn] at this
  have := dist.upper 0
  by_cases e : j = 0
  · rw [e] at h; omega
  omega

theorem even.ready (size : 2 ≤ k) (l : Lift k f) (dist : Distance f n) (le : k ≤ n) :
    Realizes k (even k) f n := by
  exact ((calendar (by omega : 0 < k)).model l).atDistance dist ((enough size).mpr le)

theorem even.turns (size : 2 ≤ k) (l : Lift k f) (normal : Normal k f) :
    ∃ b : Int, ∃ n : Nat, (b = 0 ∨ b = 1) ∧ (n : Int) ≤ 2*k-1 ∧ Realizes k (even k) (offset f 0 (b*k)) n := by
  obtain ⟨d,dist⟩ := l.turn.distance (by omega : 0 < k)
  obtain ⟨lo,hi⟩ := normal.distance l dist
  by_cases le : k ≤ d
  · refine ⟨0,d.toNat,Or.inl rfl,by omega,?_⟩
    apply ready size (l.offsets _ _) _ (by omega)
    have := dist.offsets 0 (0*k)
    rwa [show d+0+0*k = (d.toNat : Int) by omega] at this
  refine ⟨1,(d+k).toNat,Or.inr rfl,by omega,?_⟩
  apply ready size (l.offsets _ _) _ (by omega)
  have := dist.offsets 0 (1*k)
  rwa [show d+0+1*k = ((d+k).toNat : Int) by omega] at this

/-- Positions 0 and 1 map to 1. All remaining positions in
the first period map to k+1. -/
def hard (k : Int) := ramp k 2 (k-1) (k-1)

theorem hard.first (size : 2 ≤ k) : hard k 0 = 1 ∧ hard k 1 = 1 := by
  unfold hard ramp
  rw [show 0-(2 : Int) = k-2-k by omega, show 1-(2 : Int) = k-1-k by omega]
  rw [show (k-2-k)%k = k-2 by rw [Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]]
  rw [show (k-1-k)%k = k-1 by rw [Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]]
  omega

theorem hard.impossible (size : 2 ≤ k) : ¬ Realizes k (even k) (hard k) n := by
  intro program
  have lack : even k (1+(k-1)-k+2+2*0)-even k 1 ≤ 0 := by
    rw [show 1+(k-1)-k+2+2*0 = 2 by omega,even.first (by omega) (by omega),even.first (by omega) (by omega)]
    omega
  have obstruction := ramp.obstruction (n := n) (even.calendar (by omega : 0 < k)) (by omega) (by omega) lack
  apply obstruction
  have backwards : 1-(k-1-0) = 2-k := by omega
  rw [backwards,Int.sub_zero]
  suffices h : ramp k (2-k) (k-1) (k-1) = hard k by rwa [h]
  funext x
  unfold hard ramp
  rw [show x-(2-k) = x-2+k by omega,Int.add_emod_right]

theorem hard.long (size : 2 ≤ k) (program : Realizes k (even k) (offset (hard k) 0 (b*k)) n) :
    2*k-1 ≤ n := by
  have slot := program.bound 1
  unfold offset at slot
  rw [Int.add_zero,(first size).2] at slot
  by_cases zero : b = 0
  · rw [zero,Int.zero_mul,show offset (hard k) 0 0 = hard k by funext; simp [offset]] at program
    exact (impossible size program).elim
  have pos : 1 ≤ b := by
    apply Int.le_of_not_gt
    intro h
    have := Int.mul_neg_of_neg_of_pos (by omega : b < 0) (by omega : 0 < k)
    omega
  have := Int.mul_le_mul_of_nonneg_right pos (by omega : 0 ≤ k)
  obtain ⟨i,h⟩ := ((ramp.distance (by omega : 0 < k) 2 (k-1) (by omega : 0 ≤ k-1)).offsets 0 (b*k)).hit
  have bound := program.bound i
  unfold hard at bound
  omega

end Pinwheel.Collective.Synthesis
