import Pinwheel.Collective.TimedEdge

/-! Arbitrary low length for a reusable veto. An ordinary hit both
spends a credit and disarms the guard for a programmable time. -/
namespace Pinwheel.Collective.Team

open Classical Program.StreamingReady Pipeline Skew Strobe
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {base : BitVec 3}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}

def stride (u : Fin 256) := u.val+4
def period (u : Fin 256) := 2*u.val+2
def probe (u : Fin 256) (t : Nat) := t+u.val+3

/-- A second output can stay enabled while the event pin opens. -/
def outputMode (base : BitVec 3) : Shape := ⟨veto.pulse,{enabled := base},true⟩

structure Begin (h : Execution bus p) (u : Fin 256) (t n : Nat)
    (base : BitVec 3 := 0) : Prop where
  atTick : ∃ f, f+u.val+3 = t ∧ p.fetch 0 = some ((outputMode base).word u) ∧
    (h.input f).command = 3 ∧ (h.state f).canStart (h.input f) ∧
    (h.input f).startCount.toNat = n+1
  last : Alignment.Final h t

theorem lowTrain (size : k < 256)
    (go : Active (outputMode base) (h.state t) .low n veto.pulse (BitVec.ofNat 8 k) u) :
    Active (outputMode base) (h.state (t+k+1)) .waiting n (outputMode base).rest 0 u ∧
    ∀ i, t ≤ i → i ≤ t+k → (h.state i).pins = veto.pulse := by
  induction k generalizing t
  · exact ⟨go.back,fun i lo hi => by rw [show i = t by omega]; exact go.2.2.2.2.2⟩
  rename_i k ih
  have nz : BitVec.ofNat 8 (k+1) ≠ 0#8 := by
    intro eq
    have := congrArg BitVec.toNat eq
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt size] at this
  have next := go.decrement nz
  rw [show BitVec.ofNat 8 (k+1) - 1 = BitVec.ofNat 8 k by
    rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _] at next
  obtain ⟨wait,pins⟩ := ih (by omega) next
  rw [show t+(k+1) = t+1+k by omega]
  refine ⟨wait,?_⟩
  intro i lo hi
  rcases Nat.eq_or_lt_of_le lo with rfl|gt
  · exact go.2.2.2.2.2
  exact pins i gt hi

theorem train (go : Active (outputMode base) (h.state t) .boundary n veto.pulse 0 u) :
    Active (outputMode base) (h.state (t+u.val+2)) .waiting n (outputMode base).rest 0 u ∧
    ∀ i, t ≤ i → i < t+u.val+2 → (h.state i).pins = veto.pulse := by
  obtain ⟨wait,pins⟩ := lowTrain u.isLt go.reserve
  rw [show t+1+u.val+1 = t+u.val+2 by omega] at wait
  refine ⟨wait,?_⟩
  intro i lo hi
  rcases Nat.eq_or_lt_of_le lo with rfl|gt
  · exact go.2.2.2.2.2
  exact pins i gt (by omega)

theorem Begin.wait (start : Begin h u t n base) : Waiting (outputMode base) h (t-1) (n+1) u := by
  obtain ⟨f,eq,word,cmd,ok,count⟩ := start.atTick
  have ready := (train (base := base) (command (g := outputMode base) word cmd ok count)).1
  unfold Waiting
  rw [show t-1+2 = f+2+u.val+2 by omega]
  exact ready

theorem fire (ready : Waiting (outputMode base) h t (n+2) u) (event : contact h t) :
    Waiting (outputMode base) h (t+stride u) (n+1) u ∧
    ∀ i, t+4 ≤ i → i ≤ t+u.val+5 → (h.state i).pins = veto.pulse := by
  obtain ⟨wait,pins⟩ := train (ready.enter event).next
  unfold Waiting stride
  rw [show t+(u.val+4)+2 = t+3+1+u.val+2 by omega]
  exact ⟨wait,fun i lo hi => pins i lo (by omega)⟩

end Pinwheel.Collective.Team
