import Pinwheel.Collective.SensorPrefix

/-! The Pareto frontier for one periodic row. Charge the bits
read and the cycles occupied by the stream. Add five ticks to bound the
time to HALT from the selection origin, including fetch and the waits
before the stream. -/
namespace Pinwheel.Collective.Sensor

variable {bits ticks : Nat}

def Fits (goal : List Nat → Prop) (bits ticks : Nat) :=
  ∃ s p n : Nat, Feasible s p ∧ n ≤ bits ∧ p*n ≤ ticks ∧ goal (times s p n)

theorem nominal : Fits Samples bits ticks ↔
    3 ≤ bits ∧ 30 ≤ ticks ∨ 4 ≤ bits ∧ 16 ≤ ticks ∨ 5 ≤ bits ∧ 15 ≤ ticks := by
  constructor
  · rintro ⟨s,p,n,shape,le,budget,ok⟩
    have h := ok.basis shape
    rcases h with ⟨rfl,rfl,_⟩|⟨_,rfl|rfl,_⟩|⟨(⟨_,rfl⟩|⟨_,rfl⟩),_⟩ <;> omega
  rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩)
  · exact ⟨4,10,_,⟨by decide,by decide⟩,a,b,Basis.read (by simp [Basis])⟩
  · exact ⟨4,4,_,⟨by decide,by decide⟩,a,b,Basis.read (by simp [Basis])⟩
  · exact ⟨3,3,_,⟨by decide,by decide⟩,a,b,Basis.read (by simp [Basis])⟩

theorem common : Fits (fun ts => Tolerates ts 1) bits ticks ↔ 4 ≤ bits ∧ 16 ≤ ticks := by
  constructor
  · rintro ⟨s,p,n,shape,le,budget,ok⟩
    obtain ⟨rfl,h,more⟩ := (slipped shape).mp ok
    rcases h with rfl|rfl <;> omega
  rintro ⟨a,b⟩
  have shape : Feasible 4 4 := ⟨by decide,by decide⟩
  exact ⟨4,4,_,shape,a,b,(slipped shape).mpr ⟨rfl,Or.inl rfl,Nat.le_refl _⟩⟩

theorem independent : Fits (fun ts => Robust ts 1) bits ticks ↔ 4 ≤ bits ∧ 20 ≤ ticks := by
  constructor
  · rintro ⟨s,p,n,shape,le,budget,ok⟩
    obtain ⟨rfl,rfl,more⟩ := (scattered shape).mp ok
    omega
  rintro ⟨a,b⟩
  have shape : Feasible 4 5 := ⟨by decide,by decide⟩
  exact ⟨4,5,_,shape,a,b,(scattered shape).mpr ⟨rfl,rfl,Nat.le_refl _⟩⟩

theorem neverTwo : ¬Fits (fun ts => Tolerates ts 2) bits ticks := by
  rintro ⟨s,p,n,⟨lo,hi⟩,_,_,ok⟩
  have := (clock.mp ok).1
  omega

end Pinwheel.Collective.Sensor
