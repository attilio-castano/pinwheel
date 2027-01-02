import Pinwheel.Collective.DeadlineProfiles

/-! The greatest timing score selects an optimum and is robust to bounded error. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}

def signal (A : Nat) (b : Nat → Nat) (gs : List Nat) (i : Nat) :=
  score A b i (lack A gs i)

def Wins (A m : Nat) (b : Nat → Nat) (gs : List Nat) (i : Nat) :=
  i ≤ m ∧ ∀ j, j ≤ m → signal A b gs j ≤ signal A b gs i

theorem win (A m : Nat) (b : Nat → Nat) (gs : List Nat) : ∃ i, Wins A m b gs i := by
  obtain ⟨i,top⟩ := findLast (signal A b gs) m
  exact ⟨i,top.idx,top.peak⟩

theorem Wins.worst (w : Wins A m b gs i) (h : Gaps A m b g) (hj : j ≤ m) :
    lack A gs j ≤ lack A gs i := by
  apply Nat.le_of_not_gt
  intro lt
  have gap := h.order _ _ _ _ hj w.1 (Nat.sub_le j _) (Nat.sub_le i _) lt
  have top := w.2 j hj
  have := h.positive
  unfold signal at top
  unfold lack at top
  omega

theorem Wins.minimum (w : Wins A m b gs i) (h : Gaps A m b g) :
    Minimum A m gs (lack A gs i) := by
  constructor
  · apply Covers.sufficient
    intro j hj
    have := w.worst h hj
    unfold lack at *
    omega
  intro x cover
  have := cover.necessary i w.1
  unfold lack
  omega

theorem Wins.latest (w : Wins A m b gs i) (h : Gaps A m b g) (l : Labeled A m b g)
    (pos : 0 < lack A gs i) : Last (lack A gs) m i := by
  refine ⟨w.1,fun j hj => w.worst h hj,?_⟩
  intro j hj le
  have eq := Nat.le_antisymm (w.worst h hj) le
  apply Nat.le_of_not_gt
  intro lt
  have diff := l i j _ lt hj pos (Nat.sub_le _ _)
  have top := w.2 j hj
  unfold signal at top
  rw [eq] at top
  have := h.positive
  omega

theorem Gaps.identify (h : Gaps A m b g) (l : Labeled A m b g)
    (hi : i ≤ m) (hj : j ≤ m) (ui : u ≤ i) (vj : v ≤ j)
    (x : score A b i u < score A b j v + g) (y : score A b j v < score A b i u + g) :
    u = v ∧ (0 < u → i = j) := by
  have eq := h.different hi hj ui vj x y
  subst v
  refine ⟨rfl,?_⟩
  intro pos
  rcases Nat.lt_trichotomy i j with less|same|more
  · have := l i j u less hj pos ui
    omega
  · exact same
  have := l j i u more hi pos vj
  omega

end Pinwheel.Collective.Deadline
