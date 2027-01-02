import Pinwheel.Collective.SensorTransmit

/-! A causal peer. It counts previous rising edges and supplies the
next data level one tick after a rise. The programmed timestamps
do not appear in its definition. -/
namespace Pinwheel.Collective.Sensor

def rise (c : Nat → Bool) (t : Nat) : Bool :=
  c t && (decide (t = 0) || !c (t-1))

def rises (c : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => rises c t + (rise c t).toNat

def response (v : BitVec 24) (d : Nat) (c : Nat → Bool) (t : Nat) :=
  if t < d then true
  else if rises c t = 0 then false
  else if rises c t ≤ 24 then v.getMsbD (rises c t - 1)
  else true

variable {d t u : Nat} {x : Label}

theorem dataEdge (early : t ≤ d+244) :
    rise (sck x d) t = true ↔ d+4 ≤ t ∧ (t-(d+4))%10 = 0 := by
  by_cases end0 : t = d+244
  · subst t
    simp [rise,sck,level]
    cases x <;> decide
  simp only [rise,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    sck,if_pos (show t < d+244 by omega),if_pos (show t-1 < d+244 by omega)]
  split <;> try split
  all_goals simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  all_goals grind

theorem progress (early : t ≤ d+245) :
    rises (sck x d) t = (t+5-d)/10 := by
  induction t
  · rw [rises]
    omega
  rename_i t ih
  rw [rises, ih (by omega)]
  have mark := dataEdge (x:=x) (t:=t) (d:=d) (by omega)
  cases h : rise (sck x d) t
  · rw [h] at mark
    simp at mark ⊢
    omega
  rw [h] at mark
  simp at mark ⊢
  omega

theorem countUp (c : Nat → Bool) (le : t ≤ u) : rises c t ≤ rises c u := by
  induction le
  · exact Nat.le_refl _
  rename_i u _ ih
  rw [rises]
  omega

theorem respond (v : BitVec 24) (d : Nat) (x : Label) :
    response v d (sck x d) = dout v d := by
  funext t
  by_cases done : d+245 ≤ t
  · have lt : 24 < rises (sck x d) t := by
      have count := countUp (sck x d) done
      rw [progress (Nat.le_refl (d+245))] at count
      omega
    simp [response, released done, show ¬ t < d by omega, show rises (sck x d) t ≠ 0 by omega,
      Nat.not_le_of_lt lt]
  unfold response dout
  rw [progress (by omega)]
  split <;> try rfl
  split
  · rw [if_pos (by omega)]
  split
  · rw [if_neg (by omega),if_pos (by omega),show (t+5-d)/10-1 = (t-(d+5))/10 by omega]
  omega

end Pinwheel.Collective.Sensor
