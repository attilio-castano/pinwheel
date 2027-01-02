import Pinwheel.Collective.SensorSchedule

/-! Uniform suffix delay and independent sample delay give different
optimal clocks. Neither model changes the sensor itself. -/
namespace Pinwheel.Collective.Sensor

open Label

/-- Each reading has a single unknown suffix delay. Multiple words for
one answer are allowed, as long as no other answer can emit them. -/
def Tolerates (ts : List Nat) (bound : Nat) : Prop :=
  ∀ (x y : Label) (i j : Nat), i ≤ bound → j ≤ bound →
    ts.map (delayed x i) = ts.map (delayed y j) → x = y

def Stable (ts : List Nat) (bound : Nat) : Prop :=
  ∀ (x : Label) (i : Nat), i ≤ bound → ∀ t ∈ ts, delayed x i t = level x t

def Robust (ts : List Nat) (bound : Nat) : Prop :=
  ∀ (x y : Label) (i j : Nat → Nat), (∀ t, i t ≤ bound) → (∀ t, j t ≤ bound) →
    ts.map (fun t => delayed x (i t) t) = ts.map (fun t => delayed y (j t) t) → x = y

variable {ts : List Nat} {s p n : Nat}

theorem Robust.uniform (ok : Robust ts n) : Tolerates ts n := by
  intro x y i j hi hj
  exact ok x y (fun _ => i) (fun _ => j) (fun _ => hi) (fun _ => hj)

theorem Stable.robust (same : Stable ts n) (separate : Samples ts) : Robust ts n := by
  intro x y i j hi hj eq
  apply separate x y
  rw [List.map_inj_left] at eq ⊢
  intro t ht
  rw [← same x _ (hi t) t ht, ← same y _ (hj t) t ht, eq t ht]

theorem Tolerates.ideal (ok : Tolerates ts n) : Samples ts := by
  intro x y
  simpa [delayed] using ok x y 0 0 (Nat.zero_le _) (Nat.zero_le _)

theorem Tolerates.shift (ok : Tolerates (ts.map Nat.succ) 1) : Samples ts := by
  intro x y
  simpa [List.map_map, Function.comp_def, delayed] using ok x y 1 1 (by decide) (by decide)

theorem noTriple (s p : Nat) : ¬Tolerates (three s p) 1 := by
  intro ok
  have now := triples.mp ok.ideal
  obtain ⟨s,rfl⟩ : ∃ a, a+1 = s := ⟨s-1, by omega⟩
  have late : Tolerates ((three s p).map Nat.succ) 1 := by simpa [three, Nat.succ_add] using ok
  have := triples.mp late.shift
  omega

theorem uniformClocks : Tolerates (four s p) 1 ↔ s = 4 ∧ (p = 4 ∨ p = 5) := by
  constructor
  · intro ok
    have now := quadruples ok.ideal
    obtain ⟨s,rfl⟩ : ∃ a, a+1 = s := ⟨s-1, by omega⟩
    have late : Tolerates ((four s p).map Nat.succ) 1 := by simpa [four, Nat.succ_add] using ok
    have := quadruples late.shift
    omega
  rintro ⟨rfl, rfl|rfl⟩ x y i j hi hj
  all_goals have a : i = 0 ∨ i = 1 := by omega
  all_goals have b : j = 0 ∨ j = 1 := by omega
  all_goals rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> cases x <;> cases y <;> decide +kernel

theorem steady : Stable (four 4 5) 1 := by
  intro x i hi t ht
  have : i = 0 ∨ i = 1 := by omega
  simp [four] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> rcases this with rfl|rfl <;> cases x <;> decide +kernel

theorem independentClocks : Robust (four s p) 1 ↔ s = 4 ∧ p = 5 := by
  constructor
  · intro ok
    obtain ⟨rfl,h⟩ := uniformClocks.mp ok.uniform
    rcases h with rfl|rfl
    · have collide := ok even b32 (fun _ => 0) (fun t => if t = 12 then 1 else 0)
        (fun _ => by decide) (fun t => by split <;> decide) (by decide +kernel)
      contradiction
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact steady.robust (uniformClocks.mpr ⟨rfl,Or.inr rfl⟩).ideal

theorem irregular : Robust [4,7,17] 1 := by
  apply Stable.robust
  · intro x i hi t ht
    have : i = 0 ∨ i = 1 := by omega
    simp at ht
    rcases ht with rfl|rfl|rfl <;> rcases this with rfl|rfl <;> cases x <;> decide +kernel
  apply Gaps.read
  simp [Gaps]

/-- Extending the three-tick pulse by two ticks can reproduce every
single level of the five-tick pulse, on any schedule. -/
theorem stretch (ts : List Nat) : ¬Robust ts 2 := by
  intro ok
  have eq : odd = even := by
    apply ok odd even (fun t => if t < 3 then 0 else 2) (fun _ => 0)
    · intro t
      split <;> decide
    · exact fun _ => by decide
    apply List.map_congr_left
    intro t _
    by_cases a : t < 3
    · simp [delayed, level, a, show t < 5 by omega]
    simp [delayed, level, a, show 2 ≤ t by omega]
    omega
  contradiction

end Pinwheel.Collective.Sensor
