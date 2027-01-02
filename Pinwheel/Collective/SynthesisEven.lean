import Pinwheel.Collective.SynthesisRotate

/-! Alternating checkpoint decisions. The two consecutive even positions across an odd seam are intentional. -/
namespace Pinwheel.Collective.Synthesis

variable {f c w : Map} {k r m i j z : Int} {n t : Nat}

def permit (k i : Int) : Int := if i%k%2 = 0 then 1 else 0

def even (k : Int) := tally (permit k)

variable {q : Int}

theorem even.next (k j : Int) : even k (j+1) = even k j + permit k j := by
  exact tally.next _ _

theorem even.unit (k : Int) : UnitSteps (even k) := by
  intro j
  rw [next]
  unfold permit
  split <;> omega

theorem even.first (lo : 0 ≤ j) (hi : j ≤ k) : even k j = (j+1)/2 := by
  revert hi
  refine interval (i := 0) (P := fun x => x ≤ k → even k x = (x+1)/2) (fun _ => rfl) ?_ lo
  intro x nonneg ih bound
  rw [next,ih (by omega)]
  unfold permit
  rw [Int.emod_eq_of_lt nonneg (by omega : x < k)]
  split <;> omega

theorem even.calendar (pos : 0 < k) : Waits k ((k+1)/2) (even k) := by
  refine ⟨pos,unit k,?_⟩
  rw [← first (by omega : 0 ≤ k) (Int.le_refl k)]
  apply tally.period
  intro i
  simp [permit,Int.add_emod_right]

theorem even.pair (pos : 0 < k) (j) : even k j+1 ≤ even k (j+2) := by
  rw [show j+2 = j+1+1 by omega,next,next]
  have := residueNext pos j
  unfold permit
  rcases this with eq | ⟨eq,_⟩ <;> rw [eq] <;> split <;> split <;> omega

theorem even.pairs (pos : 0 < k) (j) (lo : 0 ≤ q) : even k j+q ≤ even k (j+2*q) := by
  refine interval (i := 0) (P := fun x => even k j+x ≤ even k (j+2*x)) (by simp) ?_ lo
  intro x _ ih
  have := pair pos (j+2*x)
  rw [show j+2*(x+1) = j+2*x+2 by omega]
  omega

theorem even.enough (size : 2 ≤ k) {d : Int} : Enough k (even k) d ↔ k ≤ d := by
  constructor
  · intro room
    have odd : even k (1+1) = even k 1 := by rw [first (by omega) (by omega),first (by omega) (by omega)]; rfl
    have lack := room 1 0 (by omega) (by omega)
    apply Int.le_of_not_gt
    intro small
    have := (unit k).sorted (1+d-k+2+2*0) (1+1) (by omega)
    omega
  intro le i q lo _
  have := pairs (by omega : 0 < k) i (by omega : 0 ≤ q+1)
  have := (unit k).sorted (i+2*(q+1)) (i+d-k+2+2*q) (by omega)
  omega

theorem even.someRoom (size : 2 ≤ k) {d : Int} : SomeRoom k (even k) d ↔ k-1 ≤ d := by
  constructor
  · intro room
    obtain ⟨i,h⟩ := room 0 (by omega) (by omega)
    apply Int.le_of_not_gt
    intro small
    have := (unit k).sorted (i+d-k+2+2*0) i (by omega)
    omega
  intro le q lo _
  refine ⟨0,?_⟩
  have := first (by omega : (0 : Int) ≤ 1) (by omega : 1 ≤ k)
  have := pairs (by omega : 0 < k) 1 lo
  have := (unit k).sorted (1+2*q) (0+d-k+2+2*q) (by omega)
  rw [show even k 0 = 0 by rfl]
  omega

theorem even.one (size : 2 ≤ k) :
    (∀ f, Lift k f → ∃ s, Realizes k (even k) (offset f s 0) n) ↔ k ≤ n := by
  rw [universalStart (calendar (by omega : 0 < k)),enough size]

theorem even.two (size : 2 ≤ k) :
    (∀ f, Lift k f → ∃ s e, Realizes k (even k) (offset f s e) n) ↔ k-1 ≤ n := by
  rw [universalOffsets (calendar (by omega : 0 < k)) size,someRoom size]

end Pinwheel.Collective.Synthesis
