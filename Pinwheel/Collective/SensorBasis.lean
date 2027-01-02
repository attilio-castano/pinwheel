import Pinwheel.Collective.SensorRegular

/-! All periodic schedules of a single receiving row, with no
bound on count or on the two durations. A longer successful schedule
always starts with one of seven short ones. -/
namespace Pinwheel.Collective.Sensor

open Label

variable {s p n m : Nat}

/-- A stream samples first at low + 3, then every low + high + 3 ticks.
Both stored durations may be zero. -/
def Feasible (s p : Nat) := 3 ≤ s ∧ s ≤ p

def Basis (s p n : Nat) :=
  (s = 3 ∧ p = 3 ∧ 5 ≤ n) ∨
  ((s = 3 ∨ s = 4) ∧ (p = 4 ∨ p = 5) ∧ 4 ≤ n) ∨
  ((s = 3 ∧ p = 11 ∨ s = 4 ∧ p = 10) ∧ 3 ≤ n)

theorem Samples.basis (ok : Samples (times s p n)) (shape : Feasible s p) :
    Basis s p n := by
  obtain ⟨lo,le⟩ := shape
  obtain ⟨⟨a,ma,ha⟩,⟨b,mb,hb⟩,⟨c,mc,hc⟩⟩ := ok.gaps
  simp only [times,List.mem_map,List.mem_range] at ma mb mc
  obtain ⟨i,_,rfl⟩ := ma
  obtain ⟨j,hj,rfl⟩ := mb
  obtain ⟨k,hk,rfl⟩ := mc
  have h := Nat.mul_le_mul_right j (show 3 ≤ p by omega)
  have pos : j ≠ 0 := by
    rintro rfl
    simp at hb
    omega
  have bj : p*j = p ∨ p*j = 2*p ∨ p*j = 3*p := by
    have hj' : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl|rfl|rfl <;> simp [Nat.mul_comm]
  have pitches : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 := by omega
  unfold Basis
  rcases pitches with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem earlier {k : Nat} (le : m ≤ n) (mem : k ∈ times s p m) :
    k ∈ times s p n := by
  simp only [times,List.mem_map,List.mem_range] at *
  obtain ⟨i,hi,rfl⟩ := mem
  exact ⟨i,Nat.lt_of_lt_of_le hi le,rfl⟩

theorem samePrefix {X : Type} {f g : Nat → X} (eq : (times s p n).map f = (times s p n).map g)
    (le : m ≤ n) : (times s p m).map f = (times s p m).map g := by
  rw [List.map_inj_left] at eq ⊢
  exact fun k mem => eq k (earlier le mem)

theorem Samples.extend (ok : Samples (times s p m)) (le : m ≤ n) : Samples (times s p n) := by
  exact fun x y eq => ok x y (samePrefix eq le)

theorem Basis.read (ok : Basis s p n) : Samples (times s p n) := by
  rcases ok with ⟨rfl,rfl,more⟩|⟨a,b,more⟩|⟨c,more⟩
  · apply Samples.extend _ more
    apply Gaps.read
    simp [Gaps,times,List.range_succ]
  · apply Samples.extend _ more
    apply Gaps.read
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp [Gaps,times,List.range_succ]
  apply Samples.extend _ more
  apply Gaps.read
  rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Gaps,times,List.range_succ]

end Pinwheel.Collective.Sensor
