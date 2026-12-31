import Pinwheel.Collective.TeamSelect

/-! One of the three counter pins stays low throughout the countdown.
With no host activity after the start it opens exactly once. -/
namespace Pinwheel.Collective.Address

open Classical Program.StreamingReady Pipeline Skew Team
open Strobe hiding hits
open Options (hits)
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}

/-- Rest and pulse both sink output one. -/
def flag : BitVec 3 := 2

def held (h : Execution bus p) (i : Nat) := output h (1:Fin 3) i

def Hold (h : Execution bus p) (a b : Nat) :=
  ∀ i, a ≤ i → i < b → held h i

theorem lead (go : Waiting (outputMode flag) h t (k+1) u) (hit : contact h t) :
    Hold h (t+2) (t+4) := by
  intro i lo hi
  rcases (show i = t+2 ∨ i = t+3 by omega) with rfl|rfl
  · rw [held,output,go.pins]; rfl
  rw [held,output,(go.enter hit).2.2.2.2.2]; rfl

theorem tail (ready : Waiting (outputMode flag) h (e+d) (k+1) u)
    (first : contact h (e+d)) (flush : Flush h u e) (last : Alignment.Final h e) :
    Hold h (e+d+2) (after u e k+d+5) ∧ Resting h (after u e k+d+5) := by
  induction k generalizing d
  · obtain ⟨_,pulse,free⟩ := ready.finish (last.later (by omega)) first
    simp only [after,Nat.mul_zero,Nat.add_zero]
    refine ⟨?_,free⟩
    intro i lo hi
    by_cases lt : i < e+d+4
    · exact lead ready first _ lo lt
    rw [held,output,show i = e+d+4 by omega,pulse]
    rfl
  rename_i k ih
  obtain ⟨wait,pins⟩ := fire ready first
  rw [show e+d+stride u = e+(d+stride u) by omega] at wait
  obtain ⟨busy,free⟩ := ih wait (flush.rest _ (by omega))
  rw [show after u e (k+1)+d = after u e k+(d+stride u) by unfold after; rw [Nat.mul_succ]; omega]
  refine ⟨?_,free⟩
  intro i lo hi
  by_cases lt : i < e+d+4
  · exact lead ready first _ lo lt
  by_cases gt : e+(d+stride u)+2 ≤ i
  · exact busy _ gt hi
  rw [held,output,pins i (by omega) (by unfold stride at gt; omega)]
  rfl

theorem unbroken (go : Waiting (outputMode flag) h e (k+1) u)
    (flush : Flush h u e) (last : Alignment.Final h e) :
    ∃ d, d < 2 ∧ Hold h (e+2) (after u e k+d+5) ∧ Resting h (after u e k+d+5) := by
  obtain ⟨d,small,wait,hit⟩ := flush.prepare go
  obtain ⟨busy,free⟩ := tail wait hit flush last
  refine ⟨d,small,?_,free⟩
  intro i lo hi
  by_cases le : e+d+2 ≤ i
  · exact busy i le hi
  rw [held,output,show i = e+2 by omega,go.pins]
  rfl

theorem opening (go : Waiting (outputMode flag) h e (k+1) u)
    (flush : Flush h u e) (last : Alignment.Final h e) (lag : Lag) :
    ∃ i, after u e k+5 ≤ i ∧ i ≤ after u e k+7 ∧ quietPin h 1 lag i ∧
      ∀ j, e+3 ≤ j → j < i → ¬quietPin h 1 lag j := by
  obtain ⟨d,small,busy,free⟩ := unbroken go flush last
  have lo : e ≤ after u e k := Nat.le_add_right _ _
  have letGo : quietPin h 1 lag (after u e k+7) := by
    have := lag.prior (after u e k+7)
    simp [quietPin,Lag.sees,output,free (lag.tick (after u e k+7)) (by omega)]
  obtain ⟨i,⟨late,yes⟩,least⟩ := Pooling.leastOf
    (fun j => e+3 ≤ j ∧ quietPin h 1 lag j) _ ⟨by omega,letGo⟩
  refine ⟨i,?_,least _ ⟨by omega,letGo⟩,yes,
    fun j low high seen => (Nat.not_le_of_lt high) (least _ ⟨low,seen⟩)⟩
  apply Nat.le_of_not_gt
  intro early
  have := lag.prior i
  have := lag.now i
  exact yes (busy _ (by omega) (by omega))

end Pinwheel.Collective.Address
