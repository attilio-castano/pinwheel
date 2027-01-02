import Pinwheel.Collective.SensorChain

/-! Which periodic receivers can decode this chain? The test times
are arbitrary naturals, with no upper bound on the first time or the stride. -/
namespace Pinwheel.Collective.Sensor

open Label

abbrev Gaps (ts : List Nat) :=
  (∃ t ∈ ts, 3 ≤ t ∧ t < 5) ∧
  (∃ t ∈ ts, 5 ≤ t ∧ t < 8 ∨ 12 ≤ t ∧ t < 15) ∧
  (∃ t ∈ ts, 15 ≤ t ∧ t < 20 ∨ 24 ≤ t ∧ t < 27)

def Samples (ts : List Nat) := Distinct (fun x => ts.map (level x))

variable {ts : List Nat} {s p : Nat}

theorem Samples.gaps (ok : Samples ts) : Gaps ts := by
  have hit (x y : Label) (ne : x ≠ y) : ∃ t ∈ ts, level x t ≠ level y t := by
    apply Classical.byContradiction
    intro no
    exact ne (ok x y (List.map_congr_left fun t h => Classical.byContradiction fun diff => no ⟨t,h,diff⟩))
  obtain ⟨a,ha,ea⟩ := hit odd even (by decide)
  obtain ⟨b,hb,eb⟩ := hit even b32 (by decide)
  obtain ⟨c,hc,ec⟩ := hit b32 a64 (by decide)
  refine ⟨⟨a,ha,?_⟩,⟨b,hb,?_⟩,⟨c,hc,?_⟩⟩
  all_goals simp only [level, ne_eq, decide_eq_decide] at ea eb ec
  all_goals omega

theorem Gaps.read (hit : Gaps ts) : Samples ts := by
  intro x y eq
  obtain ⟨⟨a,ma,ha⟩,⟨b,mb,hb⟩,⟨c,mc,hc⟩⟩ := hit
  rw [List.map_inj_left] at eq
  have ea := eq a ma
  have eb := eq b mb
  have ec := eq c mc
  cases x <;> cases y <;> first | rfl | simp only [level, decide_eq_decide] at ea eb ec
  all_goals omega

def three (s p : Nat) := [s, s+p, s+2*p]

def four (s p : Nat) := [s, s+p, s+2*p, s+3*p]

theorem triples : Samples (three s p) ↔ (s = 3 ∧ p = 11 ∨ s = 4 ∧ p = 10) := by
  constructor
  · intro ok
    obtain ⟨⟨a,ma,ha⟩,⟨b,mb,hb⟩,⟨c,mc,hc⟩⟩ := ok.gaps
    simp [three] at ma mb mc
    omega
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  all_goals apply Gaps.read
  all_goals simp [Gaps, three]

theorem quadruples (ok : Samples (four s p)) :
    (s = 3 ∧ (p = 4 ∨ p = 5 ∨ p = 11)) ∨ (s = 4 ∧ (p = 4 ∨ p = 5 ∨ p = 10)) := by
  obtain ⟨⟨a,ma,ha⟩,⟨b,mb,hb⟩,⟨c,mc,hc⟩⟩ := ok.gaps
  simp [four] at ma mb mc
  have : s = a := by omega
  omega

end Pinwheel.Collective.Sensor
