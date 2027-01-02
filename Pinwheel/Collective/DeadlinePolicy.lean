import Pinwheel.Collective.DeadlinePeak
import Pinwheel.Collective.CadenceReceiver

/-! Program a policy indexed by the number of drops and, optionally, the last bottleneck. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}
open Skew
variable {data : Line} {V : Nat → Nat → Prop}

def label (r i : Nat) := if r = 0 then 0 else i

def Slot (A : Nat) (b : Nat → Nat) (g base r i u : Nat) :=
  base + 1 ≤ u + score A b i r ∧ u + score A b i r ≤ base + min 3 g

def Table (A m : Nat) (b : Nat → Nat) (g base : Nat) (V : Nat → Nat → Prop) (data : Line) :=
  ∀ i, i ≤ m → ∀ r, r ≤ i → ∀ u, Slot A b g base r i u → (data u ↔ V r (label r i))

def Agree (A m : Nat) (b : Nat → Nat) (g : Nat) (V : Nat → Nat → Prop) :=
  ∀ i j r s, i ≤ m → j ≤ m → r ≤ i → s ≤ j →
    score A b i r < score A b j s + g → score A b j s < score A b i r + g →
    (V r (label r i) ↔ V s (label s j))

theorem Gaps.unlabeled (h : Gaps A m b g) (V : Nat → Prop) :
    Agree A m b g (fun r _ => V r) := by
  intro i j r s hi hj a d x y
  rw [h.different hi hj a d x y]

theorem Gaps.labeled (h : Gaps A m b g) (l : Labeled A m b g) (V : Nat → Nat → Prop) :
    Agree A m b g V := by
  intro i j r s hi hj a d x y
  obtain ⟨eq,same⟩ := h.identify l hi hj a d x y
  subst s
  by_cases zero : r = 0
  · simp [label,zero]
  rw [same (by omega)]

theorem programmable (ok : Agree A m b g V) (x : Nat) : ∃ data, Table A m b g x V data := by
  refine ⟨fun u => ∃ i r, i ≤ m ∧ r ≤ i ∧ Slot A b g x r i u ∧ V r (label r i),?_⟩
  intro i hi r a u slot
  constructor
  · rintro ⟨j,s,hj,d,other,test⟩
    unfold Slot at slot other
    exact (ok i j r s hi hj a d (by omega) (by omega)).mpr test
  intro test
  exact ⟨i,r,hi,a,slot,test⟩

theorem combine {I : Type} {P : I → Nat → Nat → Prop} {input : I → Line}
    (ok : ∀ i, Table A m b g x (P i) (input i)) :
    Table A m b g x (fun r j => ∀ i, P i r j) (fun u => ∀ i, input i u) := by
  intro j hj r cap u slot
  exact forall_congr' (fun i => ok i j hj r cap u slot)

end Pinwheel.Collective.Deadline
