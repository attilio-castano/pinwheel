import Pinwheel.Collective.TeamRecovery

/-! Any number of missed roles costs exactly one credit. The
veto level during the checkpoint also reports the whole row. -/
namespace Pinwheel.Collective.Team

open Classical Program.StreamingReady Pipeline Skew Strobe
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {base : BitVec 3}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}
open Options (hits)
variable {ok : Prop}

structure Window (h : Execution bus p) (u : Fin 256) (t : Nat) (ok : Prop) : Prop where
  hit : ¬ok → ∃ i, t ≤ i ∧ i+2 ≤ t+u.val ∧ contact h i
  only : ∀ i, t ≤ i → i < t+period u → contact h i → ¬ok ∧ i < t+u.val

def Mark (h : Execution bus p) (u : Fin 256) (t : Nat) (ok : Prop)
    (base : BitVec 3 := 0) :=
  ∀ i, t+u.val+2 ≤ i → i ≤ t+u.val+5 → (h.state i).pins = if ok then (outputMode base).rest else veto.pulse

theorem earliest (slot : Window h u t ok) (bad : ¬ok) :
    ∃ i, t ≤ i ∧ i+2 ≤ t+u.val ∧ Silent h t i ∧ contact h i := by
  obtain ⟨j,lo,hi,on⟩ := slot.hit bad
  obtain ⟨i,⟨left,right,yes⟩,best⟩ := Pooling.leastOf
    (fun i => t ≤ i ∧ i+2 ≤ t+u.val ∧ contact h i) j ⟨lo,hi,on⟩
  refine ⟨i,left,right,?_,yes⟩
  intro m a b
  exact Bool.eq_false_iff.mpr fun live => (Nat.not_le_of_lt b)
    (best m ⟨a,by omega,live⟩)

theorem Window.pay (slot : Window h u t ok) (size : 3 ≤ u.val)
    (ready : Waiting (outputMode base) h t (n+2) u) :
    Waiting (outputMode base) h (t+period u) (n+1+Pooling.bit ok) u ∧ Mark h u t ok base := by
  by_cases yes : ok
  · have silent : Silent h t (t+period u) := fun i lo hi =>
      Bool.eq_false_iff.mpr fun live => (slot.only i lo hi live).1 yes
    rw [Pooling.bit,if_pos yes]
    refine ⟨ready.silent (by omega) silent,?_⟩
    intro i lo hi
    rw [if_pos yes]
    exact ready.rest (by omega) (by unfold period; omega) silent
  rw [Pooling.bit,if_neg yes]
  obtain ⟨i,lo,hi,no,live⟩ := earliest slot yes
  obtain ⟨wait,pins⟩ := fire (ready.silent lo no) live
  have fit : i+stride u ≤ t+period u := by unfold period stride; omega
  refine ⟨wait.silent fit ?_,?_⟩
  · intro j a b
    apply Bool.eq_false_iff.mpr
    intro on
    have := (slot.only j (by omega) b on).2
    unfold stride at a
    omega
  intro j a b
  rw [if_neg yes]
  exact pins j (by omega) (by omega)

theorem Mark.check (mark : Mark h u t ok base) (v : Fin 3) (lag : Lag)
    (clear : base[v.val] = false) :
    ∀ i, probe u t ≤ i → i < probe u t+3 → (quietPin h v lag i ↔ ok) := by
  intro i lo hi
  unfold probe at lo hi
  have := lag.now i
  have := lag.prior i
  have on : ∀ a : Fin 3, veto.pulse.enabled[a.val]'a.isLt = true := by decide +kernel
  rw [quietPin,Lag.sees,output,mark _ (by omega) (by omega)]
  by_cases yes : ok <;> simp [yes,on,outputMode,clear]

end Pinwheel.Collective.Team
