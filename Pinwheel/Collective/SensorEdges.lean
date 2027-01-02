import Pinwheel.Collective.SensorLoop

/-! Count rises at and after completion. The width code leaves
the pulse-count selection unchanged. -/
namespace Pinwheel.Collective.Sensor

open Label

def pulses : Label → Nat
  | odd | even => 25
  | b32 => 26
  | a64 => 27

def edge (x : Label) (k : Nat) :=
  (x = b32 ∨ x = a64) ∧ k = 12 ∨ x = a64 ∧ k = 24

variable {x : Label} {d k t : Nat}

theorem suffixEdge (d : Nat) (pos : 0 < k) :
    rise (sck x d) (d+244+k) = true ↔ edge x k := by
  have a (i : Nat) : sck x d (d+244+i) = level x i := by
    simp [sck,show ¬ d+244+i < d+4 by omega,show ¬ d+244+i < d+244 by omega]
  have b : sck x d (d+244+k-1) = level x (k-1) := by
    rw [show d+244+k-1=d+244+(k-1) by omega]
    exact a _
  rw [rise,a,b]
  simp only [show ¬d+244+k=0 by omega,decide_false,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true']
  cases x <;> simp only [edge,level,decide_eq_true_eq,decide_eq_false_iff_not] <;> grind

def extras (x : Label) (k : Nat) :=
  (if (x = b32 ∨ x = a64) ∧ 12 ≤ k then 1 else 0) +
  (if x = a64 ∧ 24 ≤ k then 1 else 0)

theorem total (x : Label) (d k : Nat) :
    rises (sck x d) (d+245+k) = 25 + extras x k := by
  induction k
  · rw [progress (by omega)]
    simp [extras]
    omega
  rename_i k ih
  rw [← Nat.add_assoc, rises, ih]
  have next := suffixEdge (x:=x) d (Nat.succ_pos k)
  rw [show d+244+(k+1) = d+245+k by omega] at next
  cases hit : rise (sck x d) (d+245+k)
  all_goals rw [hit] at next
  all_goals simp only [Bool.toNat_true,Bool.toNat_false,edge,extras] at next ⊢
  all_goals grind

theorem selected (late : d+244+width x ≤ t) :
    rises (sck x d) t = pulses x := by
  have pos : 1 ≤ width x := by cases x <;> decide
  obtain ⟨k,rfl⟩ : ∃ k, d+245+k=t := ⟨t-(d+245),by omega⟩
  rw [total]
  cases x <;> simp [pulses,extras,width] at late ⊢
  all_goals grind

end Pinwheel.Collective.Sensor
