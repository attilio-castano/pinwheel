import Pinwheel.Collective.SensorPeriod

/-! A sharp count for periodic readout. A query for the first high
lets the program change its origin instead. -/
namespace Pinwheel.Collective.Sensor

def times (s p n : Nat) := (List.range n).map (fun k => s+p*k)

variable {s p n : Nat}

theorem grid : Lattice (times s p n) p := by
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  simpa [Nat.mul_sub, Nat.add_sub_add_left] using Nat.dvd_mul_right p (j-i)

theorem clock : Tolerates (times s p n) 2 ↔ p = 1 ∧ s ≤ 1 ∧ 17 < s+n := by
  constructor
  · intro ok
    obtain rfl := pitch ok grid
    obtain ⟨a,ma,b,_,c,_,d,_,e,me,ha,_,_,_,_,he⟩ := ok.windows
    simp [times] at ma me
    omega
  rintro ⟨rfl,lo,hi⟩ x y i j a b eq
  apply attainable x y i j a b
  rw [List.map_inj_left] at eq ⊢
  intro t ht
  apply eq t
  simp [times]
  simp at ht
  exact ⟨t-s,by omega,by omega⟩

def First (f : Nat → Bool) (k : Nat) :=
  f k = true ∧ ∀ u, u < k → f u = false

theorem origin (x : Label) (lag k : Nat) :
    First (delayed x lag) k ↔ k = lag := by
  constructor
  · rintro ⟨hi,lo⟩
    have l := (Bool.and_eq_true _ _).mp hi
    have le := of_decide_eq_true l.1
    by_cases eq : k = lag
    · exact eq
    have h := lo lag (by omega)
    cases x <;> simp [delayed, level] at h
  rintro rfl
  constructor
  · cases x <;> simp [delayed, level]
  intro t ht
  simp [delayed, Nat.not_le_of_lt ht]

theorem anchor {ts : List Nat} (x : Label) {lag k : Nat}
    (seen : First (delayed x lag) k) :
    ts.map (fun t => delayed x lag (k+t)) = ts.map (level x) := by
  obtain rfl := (origin x lag k).mp seen
  apply List.map_congr_left
  intro t _
  simp [delayed]

/-- There is no bound on the difference of the two delays. -/
theorem aligned (x y : Label) (a b i j : Nat)
    (first : First (delayed x a) i) (second : First (delayed y b) j)
    (same : (three 4 10).map (fun t => delayed x a (i+t)) =
      (three 4 10).map (fun t => delayed y b (j+t))) : x = y := by
  rw [anchor x first, anchor y second] at same
  exact (triples (s := 4) (p := 10)).mpr (by decide) x y same

end Pinwheel.Collective.Sensor
