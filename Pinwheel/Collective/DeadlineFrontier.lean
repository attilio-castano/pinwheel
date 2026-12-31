import Pinwheel.Collective.DeadlineLimits

/-! Exact profile capacities even if the receiver is free to interpret each first time arbitrarily. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}
variable {c : Clocks A m}

def reserve (A i : Nat) := 4*((i*i)/4+1-(A+i))
def dense (i : Nat) := 2*i

theorem holds22At62 : Gaps 40 22 (reserve 40) 4 := by
  apply certify <;> decide +kernel

theorem holds16At63 : Gaps 47 16 rawSlots 3 ∧ Labeled 47 16 rawSlots 3 := by
  have h : Gaps 47 16 rawSlots 3 := by apply certify <;> decide +kernel
  refine ⟨h,labeled h ?_⟩
  unfold rawSlots
  intros
  omega

theorem holds31At121 : Gaps 90 31 (reserve 90) 4 := by
  apply certify <;> decide +kernel

theorem holds22At122 : Gaps 100 22 evenSlots 4 ∧ Labeled 100 22 evenSlots 4 := by
  have h : Gaps 100 22 evenSlots 4 := by apply certify <;> decide +kernel
  refine ⟨h,labeled h ?_⟩
  unfold evenSlots
  intros
  omega

theorem holds23At127 : Gaps 104 23 dense 2 ∧ Labeled 104 23 dense 2 := by
  have h : Gaps 104 23 dense 2 := by apply certify <;> decide +kernel
  refine ⟨h,labeled h ?_⟩
  unfold dense
  intros
  omega

theorem counts23At64 (count : Counts c g) (required : 1 ≤ g) (rates : Range c 64) : m < 23 := by
  apply Nat.lt_of_not_ge
  intro many
  have h := count.bound (by omega) rates (show 0 < 11 by decide) (by decide : 11 < 23) many
  omega

theorem labels17At64 (count : Counts c g) (codes : Labels c g)
    (required : 1 ≤ g) (rates : Range c 64) : m < 17 := by
  apply Nat.lt_of_not_ge
  intro many
  have h := codes.bound count (by omega) rates (show 0 < 9 by decide) (by decide : 9 < 17) many
  omega

theorem labels16At64 (count : Counts c g) (codes : Labels c g)
    (required : 4 ≤ g) (rates : Range c 64) : m < 16 := by
  apply Nat.lt_of_not_ge
  intro many
  have h := codes.bound count (by omega) rates (show 0 < 8 by decide) (by decide : 8 < 16) many
  omega

theorem counts32At128 (count : Counts c g) (required : 1 ≤ g) (rates : Range c 128) : m < 32 := by
  apply Nat.lt_of_not_ge
  intro many
  have h := count.bound (by omega) rates (show 0 < 16 by decide) (by decide : 16 < 32) many
  omega

theorem labels24At128 (count : Counts c g) (codes : Labels c g)
    (required : 1 ≤ g) (rates : Range c 128) : m < 24 := by
  apply Nat.lt_of_not_ge
  intro many
  have h := codes.bound count (by omega) rates (show 0 < 12 by decide) (by decide : 12 < 24) many
  omega

theorem labels23At128 (count : Counts c g) (codes : Labels c g)
    (required : 3 ≤ g) (rates : Range c 128) : m < 23 := by
  apply Nat.lt_of_not_ge
  intro many
  have h := codes.bound count (by omega) rates (show 0 < 12 by decide) (by decide : 12 < 23) many
  omega

theorem minimum22At4 (count : Counts c g) (required : 4 ≤ g) (rates : Range c D) (many : 22 ≤ m) : 62 ≤ D := by
  have h := count.bound (by omega) rates (show 0 < 11 by decide) (by decide : 11 < 22) many
  omega

theorem minimum16At3 (count : Counts c g) (codes : Labels c g)
    (required : 3 ≤ g) (rates : Range c D) (many : 16 ≤ m) : 63 ≤ D := by
  have h := codes.bound count (by omega) rates (show 0 < 8 by decide) (by decide : 8 < 16) many
  omega

theorem minimum31At4 (count : Counts c g) (required : 4 ≤ g) (rates : Range c D) (many : 31 ≤ m) : 121 ≤ D := by
  have h := count.bound (by omega) rates (show 0 < 16 by decide) (by decide : 16 < 31) many
  omega

theorem labelMinimum22At4 (count : Counts c g) (codes : Labels c g)
    (required : 4 ≤ g) (rates : Range c D) (many : 22 ≤ m) : 122 ≤ D := by
  have h := codes.bound count (by omega) rates (show 0 < 11 by decide) (by decide : 11 < 22) many
  omega

theorem minimum23At2 (count : Counts c g) (codes : Labels c g)
    (required : 2 ≤ g) (rates : Range c D) (many : 23 ≤ m) : 127 ≤ D := by
  have h := codes.bound count (by omega) rates (show 0 < 12 by decide) (by decide : 12 < 23) many
  omega

theorem minimum15At4 (count : Counts c g) (codes : Labels c g)
    (required : 4 ≤ g) (rates : Range c D) (many : 15 ≤ m) : 57 ≤ D := by
  have h := codes.bound count (by omega) rates (show 0 < 8 by decide) (by decide : 8 < 15) many
  omega

end Pinwheel.Collective.Deadline
