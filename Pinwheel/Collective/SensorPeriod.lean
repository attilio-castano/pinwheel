import Pinwheel.Collective.SensorDelay

/-! A slip of two ticks separates acquiring an origin from sampling on
a fixed clock. Even an unbounded number of level tests may not suffice. -/
namespace Pinwheel.Collective.Sensor

open Label

variable {ts : List Nat} {p : Nat}

def Lattice (ts : List Nat) (p : Nat) : Prop :=
  ∀ a ∈ ts, ∀ b ∈ ts, p ∣ b - a

theorem Tolerates.hit (ok : Tolerates ts 2) (x y : Label) (ne : x ≠ y)
    (i j : Nat) (hi : i ≤ 2) (hj : j ≤ 2) :
    ∃ t ∈ ts, delayed x i t ≠ delayed y j t := by
  apply Classical.byContradiction
  intro no
  exact ne (ok x y i j hi hj
    (List.map_congr_left fun t h => Classical.byContradiction fun diff => no ⟨t,h,diff⟩))

private theorem coprime (a b : Nat) (h : a = 3 ∨ a = 4) (j : b = 1 ∨ b = 5)
    (da : p ∣ a) (db : p ∣ b) : p = 1 := by
  apply Nat.dvd_one.mp
  rcases j with rfl|rfl
  · exact db
  rcases h with rfl|rfl
  · exact Nat.dvd_sub da (Nat.dvd_sub db da)
  exact Nat.dvd_sub db da

theorem pitch (ok : Tolerates ts 2) (grid : Lattice ts p) : p = 1 := by
  have test := ok.hit odd even (by decide)
  obtain ⟨a,ma,ha⟩ := test 2 0 (by decide) (by decide)
  obtain ⟨b,mb,hb⟩ := test 1 0 (by decide) (by decide)
  obtain ⟨c,mc,hc⟩ := test 2 1 (by decide) (by decide)
  obtain ⟨d,md,hd⟩ := ok.ideal.gaps.1
  obtain ⟨f,mf,hf⟩ := test 2 2 (by decide) (by decide)
  simp only [ne_eq] at ha hb hc hf
  rw [Bool.eq_iff_iff] at ha hb hc hf
  simp only [delayed, level, Bool.and_eq_true, decide_eq_true_eq] at ha hb hc hf
  have : a = 0 ∨ a = 1 := by omega
  rcases this with rfl | rfl
  · exact coprime _ _ (by omega) (by omega) (grid 0 ma d md) (grid 0 ma c mc)
  have : b = 0 ∨ b = 4 := by omega
  rcases this with rfl | rfl
  · exact Nat.dvd_one.mp (grid 0 mb 1 ma)
  have k : p ∣ 3 := grid 1 ma 4 mb
  have : f = 5 ∨ f = 6 := by omega
  rcases this with rfl | rfl
  · exact Nat.dvd_one.mp (Nat.dvd_sub (grid 1 ma 5 mf) k)
  exact coprime _ _ (by omega) (by omega) k (grid 1 ma 6 mf)

theorem Tolerates.windows (ok : Tolerates ts 2) :
    ∃ a ∈ ts, ∃ b ∈ ts, ∃ c ∈ ts, ∃ d ∈ ts, ∃ e ∈ ts,
      a < 2 ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧ 17 ≤ e := by
  obtain ⟨a,ma,ha⟩ := ok.hit odd even (by decide) 2 0 (by decide) (by decide)
  obtain ⟨b,mb,hb⟩ := ok.ideal.gaps.1
  obtain ⟨c,mc,hc⟩ := ok.hit odd even (by decide) 2 2 (by decide) (by decide)
  obtain ⟨d,md,hd⟩ := ok.hit even b32 (by decide) 2 2 (by decide) (by decide)
  obtain ⟨e,me,he⟩ := ok.hit b32 a64 (by decide) 2 2 (by decide) (by decide)
  refine ⟨a,ma,b,mb,c,mc,d,md,e,me,?_⟩
  simp only [ne_eq] at ha hc hd he
  rw [Bool.eq_iff_iff] at ha hc hd he
  simp only [delayed, level, Bool.and_eq_true, decide_eq_true_eq] at ha hc hd he
  omega

theorem minimum (ok : Tolerates ts 2) : 5 ≤ ts.length := by
  obtain ⟨a,ma,b,mb,c,mc,d,md,e,me,_,ab,bc,cd,de,_⟩ := ok.windows
  have sep : [a,b,c,d,e].Nodup := by
    simp
    omega
  exact sep.length_le_of_subset (by simp [ma,mb,mc,md,me])

theorem attainable : Tolerates [1,4,5,7,17] 2 := by
  intro x y i j hi hj
  have a : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have b : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> cases x <;> cases y <;> decide +kernel

end Pinwheel.Collective.Sensor
