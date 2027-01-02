import Pinwheel.Collective.OrdinalWatch

/-! Remove the echoes. Each pair of pulses now tests the current row
independently. Blank guard slots carry no grants. -/
namespace Pinwheel.Collective.Ordinal

open Classical Skew Strobe Pooling
open Alternate (Layer Path outward inward population Source)
variable {bus n k i j t q : Nat} {U : Type}
variable {p : Sheet n k 2 → Prop} {seed : Fin k → Prop} {enable : Nat → Prop}

abbrev Port (k : Nat) := Fin k × Fin 2

def can (p : Sheet n k 2 → Prop) : Layer (Port k) (Fin k) where
  gate j u := (outward (fun _ _ => 0) p).gate j (u.1,some u.2)
  edge _ _ := False

def reject (p : Sheet n k 2 → Prop) : Layer (Fin k) (Port k) where
  gate := (inward (fun _ _ => 0) p).gate
  edge b u := u.1 = b

def signals (p : Sheet n k 2 → Prop) := (can p).gate

def conflicts (p : Sheet n k 2 → Prop) (seed : Fin k → Prop) : Nat → Fin k → Prop
  | 0 => seed
  | j+1 => (reject p).fire j (signals p j)

def qualifies (p : Sheet n k 2 → Prop) (enable : Nat → Prop) (j : Nat) :=
  enable (j+1) ∧ ∀ h : j < n, Options.feasible (Options.mergeAll p) ⟨j,h⟩

theorem blank {a : Port k} : ¬signals p n a := by
  simp [signals,can,outward]

theorem path (p : Sheet n k 2 → Prop) (seed : Fin k → Prop) :
    Path (can p) (reject p) (signals p) (conflicts p seed) n := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · intro j _
    funext a
    simp [signals,Layer.fire,Alternate.free,can]
  intro a
  rw [Alternate.spent.add,bit,if_neg blank,Nat.add_zero]
  exact Alternate.spent.bound _ _ _

theorem conflict {b : Fin k} {row : Fin n} :
    conflicts p seed (row.val+1) b ↔
      Options.returnLow (fun _ _ => 0) p False row b := by
  simp [conflicts,Layer.fire,Alternate.free,reject,signals,can,outward,inward,
    Options.returnLow,row.isLt]

theorem stream :
    event (conflicts p seed) enable = qualifies p enable := by
  funext j
  apply propext
  by_cases h : j < n
  · have := Options.next.eq (fun _ _ => 0) p False ⟨j,h⟩
    simp only [Options.next,false_or] at this
    simp [event,qualifies,h,conflict (row := ⟨j,h⟩),this]
  simp [event,conflicts,Layer.fire,reject,inward,qualifies,h]

end Pinwheel.Collective.Ordinal
