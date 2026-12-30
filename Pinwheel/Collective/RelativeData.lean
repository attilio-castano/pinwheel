import Pinwheel.Collective.RelativeDrain

/-! One slot has five ticks. Each active input is high on a subset
of offsets 0 through 3 including offset 1. Greedy matches at stride
five therefore land at offset 0 or 1. -/
namespace Pinwheel.Collective.Filter.Relative

def cut (k : Nat) := 5*k+4
def pulse (s x : Word) (k : Nat) :=
  (∀ j, j < k → x j → s (5*j+1)) ∧
  ∀ t, t < cut k → s t → ∃ j, j < k ∧ x j ∧ 5*j ≤ t ∧ t ≤ 5*j+3

def Follows (s h : Word) (k : Nat) :=
  ∀ t, t < cut k → (h t ↔ s t ∧ ∀ i, i < t → h i → i+5 ≤ t)

def Recorded (x h : Word) (k : Nat) :=
  (∀ j, j < k → x j → h (5*j) ∨ h (5*j+1)) ∧
  ∀ t, t < cut k → h t → ∃ j, j < k ∧ x j ∧ 5*j ≤ t ∧ t ≤ 5*j+1

def Copy (h p : Word) (k : Nat) :=
  ∀ t, t < cut k+4 → (p t ↔ ∃ i, i < cut k ∧ h i ∧ i+4 ≤ t ∧ t ≤ i+6)

variable {k i j t : Nat} {x y h s p q : Word}

theorem early (signal : pulse s x k) (clock : Follows s h k)
    (bound : t < cut k) (yes : h t) :
    ∃ j, j < k ∧ x j ∧ 5*j ≤ t ∧ t ≤ 5*j+1 := by
  induction t using Nat.strongRecOn
  rename_i t ih
  obtain ⟨on, wait⟩ := (clock _ bound).mp yes
  obtain ⟨j, hj, marked, low, high⟩ := signal.2 _ bound on
  refine ⟨j,hj,marked,low,?_⟩
  by_cases le : t ≤ 5*j+1
  · exact le
  have first : h (5*j+1) := by
    apply (clock _ (by omega : 5*j+1 < cut k)).mpr
    refine ⟨signal.1 j hj marked, ?_⟩
    intro i hi hit
    obtain ⟨m, _, _, v, u⟩ := ih _ (by omega) (by omega) hit
    have ok := wait _ (by omega) hit
    omega
  have late := wait _ (by omega) first
  omega

theorem record (signal : pulse s x k) (clock : Follows s h k) : Recorded x h k := by
  refine ⟨?_, fun _ => early signal clock⟩
  intro j hj mark
  by_cases yes : h (5*j)
  · exact Or.inl yes
  right
  apply (clock _ (by unfold cut; omega : 5*j+1 < cut k)).mpr
  refine ⟨signal.1 j hj mark, ?_⟩
  intro i hi hit
  obtain ⟨m, _, _, lo, up⟩ := early signal clock (by unfold cut; omega) hit
  have other : i ≠ 5*j := by rintro rfl; contradiction
  omega

theorem delayed (seen : Recorded y h k) (copy : Copy h p k) (link : Link p q)
    (bound : j < k) (yes : prev y j) : q (5*j+1) := by
  cases j
  · contradiction
  rename_i j
  obtain ⟨i, hi, yes, lo, up⟩ : ∃ i, i < cut k ∧ h i ∧ 5*j ≤ i ∧ i ≤ 5*j+1 := by
    rcases seen.1 j (by omega) yes with a | a
    · exact ⟨5*j, by unfold cut; omega, a, by omega, by omega⟩
    exact ⟨5*j+1, by unfold cut; omega, a, by omega, by omega⟩
  rcases link (5*(j+1)+1) with e | e <;> rw [e] <;> apply (copy _ (by unfold cut; omega)).mpr <;>
    exact ⟨i,hi,yes,by omega,by omega⟩

theorem source (seen : Recorded y h k) (copy : Copy h p k) (link : Link p q)
    (bound : j < k) (lo : 5*j ≤ t) (up : t ≤ 5*j+3) (active : q t) : prev y j := by
  have pre : ∃ i, i < cut k ∧ h i ∧ i+4 ≤ t ∧ t ≤ i+7 := by
    rcases link t with e | e <;> rw [e] at active
    all_goals obtain ⟨i, hi, yes, a, b⟩ := (copy _ (by unfold cut; omega)).mp active
    all_goals exact ⟨i,hi,yes,by omega,by omega⟩
  obtain ⟨i, hi, yes, a, b⟩ := pre
  obtain ⟨v, _, mark, c, d⟩ := seen.2 _ hi yes
  rw [show j = v+1 by omega]
  exact mark

theorem transmit (data : pulse s x k) (seen : Recorded y h k)
    (copy : Copy h p k) (link : Link p q) :
    pulse (Gate s q) (fun i => x i && prev y i) k := by
  constructor
  · intro j bound yes
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp yes
    exact (Bool.and_eq_true _ _).mpr ⟨data.1 j bound a, delayed seen copy link bound b⟩
  intro t bound yes
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp yes
  obtain ⟨j, hj, ok, lo, hi⟩ := data.2 _ bound a
  exact ⟨j,hj,(Bool.and_eq_true _ _).mpr ⟨ok,source seen copy link hj lo hi b⟩,lo,hi⟩

theorem atSlot (seen : Recorded x h k) (clock : Follows s h k) (bound : j < k) :
    (h (5*j)).toNat + (h (5*j+1)).toNat = (x j).toNat := by
  have unique (i : Nat) (lo : 5*j ≤ i) (hi : i ≤ 5*j+1) (yes : h i) : x j := by
    obtain ⟨r, _, mark, a, b⟩ := seen.2 i (by unfold cut; omega) yes
    rwa [show j = r by omega]
  have no (a : h (5*j)) (b : h (5*j+1)) : False := by
    have le := ((clock _ (by unfold cut; omega : 5*j+1 < cut k)).mp b).2 _ (by omega) a
    omega
  have left := unique (5*j) (by omega) (by omega)
  have right := unique (5*j+1) (by omega) (by omega)
  have both := seen.1 j bound
  cases a : h (5*j) <;> cases b : h (5*j+1) <;> cases c : x j <;> simp_all

theorem blank (seen : Recorded x h k) (lo : 5*j+2 ≤ i) (hi : i ≤ 5*j+4)
    (lt : i < cut k) : h i = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨v, _, _, a, b⟩ := seen.2 _ lt yes
  omega

theorem count (seen : Recorded x h k) (clock : Follows s h k) :
    total h (cut k) = total x k := by
  have block (j : Nat) (bound : j ≤ k) : total h (5*j) = total x j := by
    induction j
    · rfl
    rename_i j ih
    rw [Nat.mul_succ]
    have cells := atSlot seen clock bound
    have nil (i : Nat) (lo : 5*j+2 ≤ i) (hi : i ≤ 5*j+4) := blank seen lo hi (by unfold cut; omega)
    simp only [total]
    rw [nil (5*j+2) (by omega) (by omega), nil (5*j+3) (by omega) (by omega),
      nil (5*j+4) (by omega) (by omega), ih (by omega)]
    simp only [Bool.toNat_false]; omega
  have quiet (i : Nat) (lo : 5*k ≤ i) (lt : i < cut k) : h i = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨v, hv, _, a, b⟩ := seen.2 _ lt yes
    omega
  unfold cut
  simp only [total]
  rw [quiet (5*k) (by omega) (by unfold cut; omega), quiet (5*k+1) (by omega) (by unfold cut; omega),
    quiet (5*k+2) (by omega) (by unfold cut; omega), quiet (5*k+3) (by omega) (by unfold cut; omega)]
  simp [block]

end Pinwheel.Collective.Filter.Relative
