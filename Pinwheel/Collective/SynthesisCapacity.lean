import Pinwheel.Collective.SynthesisCycle

/-! Sharp condition on wait positions for realizing every map of a given displacement. -/
namespace Pinwheel.Collective.Synthesis

variable {f c w : Map} {k r m i j z : Int} {n t : Nat}

/-- Each interval of this length contains at least q+1 wait positions. -/
def Enough (k : Int) (w : Map) (d : Int) :=
  ∀ i q, 0 ≤ q → q < k-1 → q < w (i+d-k+2+2*q)-w i

variable {d b q : Int}

theorem Enough.more {e : Int} (u : UnitSteps w) (h : Enough k w d) (le : d ≤ e) : Enough k w e := by
  intro i q lo hi
  have := h i q lo hi
  have := u.sorted (i+d-k+2+2*q) (i+e-k+2+2*q) (by omega)
  omega

/-- Only predecessors strictly after a fastest start b can
create a violation at the fastest duration. Locate an interval
symmetric about the two endpoints b+k−1 and b+d. -/
theorem Model.critical (a : Model k r m f c w) (hit : f b = b+d)
    (lo : b ≤ j) (hi : j < b+k) (le : i ≤ j) (late : f j-i-(c j-c i) < d) :
    b < i ∧ 0 ≤ c j-c i ∧ c j-c i < k-1 ∧
    i ≤ b+k-1-(c j-c i) ∧ b+d+(c j-c i) ≤ f j := by
  have inc := a.gap lo
  have after : b < i := by
    apply Int.lt_of_not_ge
    intro before
    have := a.cuts.bound before
    omega
  have := a.cuts.sorted b i (by omega)
  have := a.cuts.bound le
  omega

theorem Model.atDistance (a : Model k r m f c w) (dist : Distance f n)
    (room : Enough k w n) : Realizes k w f n := by
  apply sufficient a
  refine ⟨dist.upper,?_⟩
  intro i j le count
  obtain ⟨b,lo,hi,hit⟩ := dist.behind a.positive a.turn j
  apply Int.le_of_not_gt
  intro late
  obtain ⟨_,small,big,left,right⟩ := a.critical hit lo hi le late
  have := room i (c j-c i) small big
  have := a.unit.sorted (i+n-k+2+2*(c j-c i)) (f j+1) (by omega)
  omega

/-- Plateau of length a followed by a slope of one and a jump. -/
def ramp (k b d a x : Int) := x+d-min ((x-b)%k) a

variable {a : Int}

theorem residueNext (pos : 0 < k) (i : Int) :
    (i+1)%k = i%k+1 ∨ (i+1)%k = 0 ∧ i%k = k-1 := by
  have lo := Int.emod_nonneg i (by omega : k ≠ 0)
  have hi := Int.emod_lt_of_pos i pos
  rw [← Int.emod_add_emod]
  by_cases seam : i%k+1 = k
  · right; rw [seam,Int.emod_self]; omega
  left; exact Int.emod_eq_of_lt (by omega) (by omega)

theorem ramp.lift (pos : 0 < k) (b d a : Int) : Lift k (ramp k b d a) := by
  constructor
  · intro i j le
    refine interval (P := fun x => ramp k b d a i ≤ ramp k b d a x) (Int.le_refl _) ?_ le
    intro x _ ih
    have := residueNext pos (x-b)
    unfold ramp at *
    rw [show x+1-b = x-b+1 by omega]
    omega
  intro j
  unfold ramp
  rw [show j+k-b = j-b+k by omega,Int.add_emod_right]
  omega

theorem ramp.distance (pos : 0 < k) (b d) (nonneg : 0 ≤ a) : Distance (ramp k b d a) d := by
  constructor
  · intro j; have := Int.emod_nonneg (j-b) (by omega : k ≠ 0); unfold ramp; omega
  exact ⟨b,by unfold ramp; simp; omega⟩

theorem ramp.slope (lo : 0 ≤ a) (left : b+a ≤ i) (right : i < b+k) :
    ramp k b d a i = i+d-a := by
  unfold ramp
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ i-b) (by omega)]
  omega

theorem ramp.rises (model : Model k r m (ramp k b d a) c w) (lo : 0 ≤ a)
    (le : b+a ≤ j) (hi : j < b+k) : c j-c (b+a) = j-(b+a) := by
  revert hi
  refine interval (P := fun x => x < b+k → c x-c (b+a) = x-(b+a)) (by intro; omega) ?_ le
  intro x low ih bound
  have := ih (by omega)
  rw [model.count,slope lo low (by omega),slope lo (by omega) bound]
  split <;> omega

theorem ramp.obstruction (p : Waits k m w) (lo : 0 ≤ q) (hi : q < k-1)
    (bad : w (i+d-k+2+2*q)-w i ≤ q) :
    ¬ Realizes k w (ramp k (i-(k-1-q)) d (k-1-q)) n := by
  generalize ha : k-1-q = a
  generalize hb : i-a = b
  intro program
  have model := p.model (ramp.lift p.positive b d a)
  have fits := necessary model program
  have rise := ramp.rises model (by omega) (show b+a ≤ i+q by omega) (by omega)
  rw [show b+a = i by omega] at rise
  have value : ramp k b d a (i+q) = i+q+d-a := ramp.slope (by omega) (by omega) (by omega)
  have stop := fits.slow i (i+q) (by omega) (by rw [show ramp k b d a (i+q)+1 = i+d-k+2+2*q by omega]; omega)
  obtain ⟨x,fast⟩ := (ramp.distance p.positive b d (by omega : 0 ≤ a)).hit
  have := fits.fast x
  omega

/-- Sharp criterion over the entire ordered target family. The
counterexample to a failed interval is impossible at *any* length. -/
theorem universal (p : Waits k m w) :
    (∀ f, Lift k f → Distance f n → Realizes k w f n) ↔ Enough k w n := by
  constructor
  · intro all i q lo hi
    apply Int.lt_of_not_ge
    intro poor
    apply ramp.obstruction (n := n) p lo hi poor
    exact all _ (ramp.lift p.positive _ _ _) (ramp.distance p.positive _ _ (by omega))
  intro room g l dist
  exact (p.model l).atDistance dist room

end Pinwheel.Collective.Synthesis
