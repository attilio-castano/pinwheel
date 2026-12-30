import Pinwheel.Collective.RelativeData

/-! Each owner releases a three-tick pulse on every selected
slot. Each receiver may independently sample the current or
preceding raw level of every source at every tick. -/
namespace Pinwheel.Collective.Filter.Relative

variable {r k : Nat} {x s : Fin r → Word}

def common (x : Fin r → Word) (t : Nat) := decide (∀ i, x i t)

def Drive (s x : Word) (k : Nat) :=
  (∀ j, j < k → x j → s (5*j) ∧ s (5*j+1)) ∧
  (∀ t, t < cut k → s t → ∃ j, j < k ∧ x j ∧ 5*j ≤ t ∧ t ≤ 5*j+2) ∧
  ∀ t, cut k ≤ t → s t

def Row (s x : Word) (k : Nat) :=
  pulse s x k ∧ ∀ t, cut k < t → s t

def Incoming (s d : Word) := ∀ t, d t = s t ∨ d t = (decide (t ≠ 0) && s (t-1))

theorem sample {a b y : Word} (driver : Drive a y k) (link : Incoming a b) :
    Row b y k := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j bound yes
    obtain ⟨left,right⟩ := driver.1 j bound yes
    rcases link (5*j+1) with h | h <;> rw [h]
    · exact right
    simpa using left
  · intro t bound yes
    rcases link t with h | h <;> rw [h] at yes
    · obtain ⟨j,hj,xj,lo,up⟩ := driver.2.1 _ bound yes
      exact ⟨j,hj,xj,lo,by omega⟩
    have prev := ((Bool.and_eq_true _ _).mp yes).2
    obtain ⟨j, hj, xj, lo, up⟩ := driver.2.1 _ (by omega) prev
    exact ⟨j,hj,xj,by omega,by omega⟩
  intro t late
  rcases link t with h | h <;> rw [h]
  · exact driver.2.2 _ (by omega)
  exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by omega), driver.2.2 _ (by omega)⟩

theorem join (first : Fin r) (rows : ∀ i, Row (s i) (x i) k) :
    Row (common s) (common x) k := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j bound yes
    exact decide_eq_true fun i => (rows i).1.1 _ bound (of_decide_eq_true yes i)
  · intro t bound yes
    have high : ∀ i, s i t := of_decide_eq_true yes
    obtain ⟨j, hj, _, lo, up⟩ := (rows first).1.2 _ bound (high first)
    refine ⟨j,hj,decide_eq_true ?_,lo,up⟩
    intro i
    obtain ⟨v, _, mark, a, b⟩ := (rows i).1.2 _ bound (high i)
    rwa [show j = v by omega]
  intro t late
  exact decide_eq_true fun i => (rows i).2 _ late

end Pinwheel.Collective.Filter.Relative
