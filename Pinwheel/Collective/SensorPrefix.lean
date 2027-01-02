import Pinwheel.Collective.SensorBasis

/-! Exact cost of distinguishing the four settings from a delayed
suffix. First and period are row parameters. The delay change may be
common to all samples or chosen independently for each one. -/
namespace Pinwheel.Collective.Sensor

open Label

variable {s p n m : Nat}

theorem optimum (shape : Feasible s p) : Samples (times s p n) ↔ Basis s p n := by
  exact ⟨fun ok => ok.basis shape, Basis.read⟩

theorem Tolerates.first (ok : Tolerates (times s p n) 1) (shape : Feasible s p) :
    s = 4 := by
  obtain ⟨lo,le⟩ := shape
  have hit : ∃ t ∈ times s p n, delayed odd 1 t ≠ delayed even 0 t := by
    apply Classical.byContradiction
    intro no
    exact absurd (ok odd even 1 0 (by decide) (by decide)
      (List.map_congr_left fun t h => Classical.byContradiction fun diff => no ⟨t,h,diff⟩)) (by decide)
  obtain ⟨t,mt,ne⟩ := hit
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mt
  rw [ne_eq,Bool.eq_iff_iff] at ne
  simp only [delayed,level,Bool.and_eq_true,decide_eq_true_eq] at ne
  by_cases e : i = 0
  · subst i
    simp at ne
    omega
  have h := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero e)
  omega

theorem slipped (shape : Feasible s p) : Tolerates (times s p n) 1 ↔
    s = 4 ∧ (p = 4 ∨ p = 5) ∧ 4 ≤ n := by
  constructor
  · intro ok
    obtain rfl := ok.first shape
    have now := ok.ideal.basis shape
    have shifted : Tolerates ((times 3 p n).map Nat.succ) 1 := by
      rw [show (times 3 p n).map Nat.succ = times 4 p n by
        rw [times,times,List.map_map]
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply]
        omega]
      exact ok
    have late := shifted.shift.basis (show Feasible 3 p from ⟨by decide, Nat.le_trans (by decide) shape.2⟩)
    unfold Basis at now late
    omega
  rintro ⟨rfl,pitch,lo⟩ x y i j hi hj same
  apply (uniformClocks.mpr ⟨rfl,pitch⟩) x y i j hi hj
  have h := samePrefix same lo
  simpa [times,four,List.range_succ,Nat.mul_comm] using h

private theorem miss (n : Nat) : ¬Robust (times 4 4 n) 1 := by
  intro ok
  have eq : even = b32 := by
    apply ok even b32 (fun _ => 0) (fun t => if t = 12 then 1 else 0)
      (fun _ => by decide) (fun t => by split <;> decide)
    apply List.map_congr_left
    intro t mt
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mt
    rw [Bool.eq_iff_iff]
    simp only [delayed,level,Bool.and_eq_true,decide_eq_true_eq]
    split <;> omega
  contradiction

theorem scattered (shape : Feasible s p) : Robust (times s p n) 1 ↔
    s = 4 ∧ p = 5 ∧ 4 ≤ n := by
  constructor
  · intro ok
    obtain ⟨rfl,h,lo⟩ := (slipped shape).mp ok.uniform
    rcases h with rfl|rfl
    · exact False.elim (miss _ ok)
    exact ⟨rfl,rfl,lo⟩
  rintro ⟨rfl,rfl,lo⟩ x y i j hi hj same
  exact (independentClocks.mpr ⟨rfl,rfl⟩) x y i j hi hj (samePrefix same lo)

end Pinwheel.Collective.Sensor
