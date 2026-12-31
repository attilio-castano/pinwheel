import Pinwheel.Collective.StagesCapacity

/-! Universal comparisons between different strides are exactly divisibility. -/
namespace Pinwheel.Collective.Stages

open Cycle

variable {k d q r i j m n : Nat} {u w : List Bool} {b : Bool} {f : Nat → Nat}

def Dominates (d k : Nat) := ∀ w, served k 0 w ≤ served d 0 w

def probe (k : Nat) := List.replicate k true ++ [false]

theorem Serving.reduce (s : Serving w k q n f) (div : d ∣ k) : Serving w d q n f := by
  refine ⟨s.free,?_,s.order⟩
  intro i hi
  rw [← Nat.mod_mod_of_dvd (f i) div,s.label i hi,Nat.mod_mod_of_dvd _ div]

theorem compare (sm : 0 < d) (lg : 0 < k) (div : d ∣ k) (w : List Bool) :
    served k 0 w ≤ served d 0 w := by
  obtain ⟨f,s⟩ := (maximum lg w _).mpr (Nat.le_refl _)
  exact (maximum sm w _).mp ⟨f,s.reduce div⟩

theorem used (pos : 0 < k) (w : List Bool) : served k 0 w ≤ w.count false := by
  rw [← single]
  exact compare (by decide) pos (Nat.one_dvd _) w

theorem test (sm : 0 < d) (k : Nat) : 1 ≤ served d 0 (probe k) ↔ d ∣ k := by
  rw [← maximum sm]
  constructor
  · rintro ⟨f,s⟩
    have hit := s.free 0 (by decide)
    have h := s.label 0 (by decide)
    have lo : k ≤ f 0 := by
      apply Nat.le_of_not_lt
      intro lt
      rw [probe,List.getElem?_append_left (by simpa using lt),List.getElem?_replicate] at hit
      simp [lt] at hit
    have hi := (List.getElem?_eq_some_iff.mp hit).choose
    simp [probe] at hi
    apply Nat.dvd_of_mod_eq_zero
    simpa [show f 0 = k by omega] using h
  intro div
  refine ⟨fun _ => k,?_,?_,?_⟩
  · intro i _
    simp [probe]
  · intro i hi
    simp [show i = 0 by omega,Nat.mod_eq_zero_of_dvd div]
  intro i j lt hi
  omega

theorem divisors (sm : 0 < d) (lg : 0 < k) : Dominates d k ↔ d ∣ k := by
  refine ⟨fun h => ?_,compare sm lg⟩
  have := (test lg k).mpr (Nat.dvd_refl _)
  exact (test sm k).mp (Nat.le_trans this (h _))

end Pinwheel.Collective.Stages
