import Pinwheel.Collective.SensorReturn

/-! A checkable contract for each editable program. The delay
class measures what can be recovered from the queued word. Waiting
for a later edge moves the completion time separately. -/
namespace Pinwheel.Collective.Sensor

inductive Margin | blind | nominal | one | aligned deriving DecidableEq, Repr

def Margin.covers : Margin → Nat → Prop
  | .blind, _ => False
  | .nominal, d => d = 0
  | .one, d => d ≤ 1
  | .aligned, _ => True

instance (s p n : Nat) : Decidable (Basis s p n) := by
  unfold Basis
  infer_instance

abbrev OneTick (s p n : Nat) := s = 4 ∧ (p = 4 ∨ p = 5) ∧ 4 ≤ n

def Plan.margin (r : Plan) :=
  if Basis r.first r.stride r.samples then
    if r.ref = .edge then Margin.aligned
    else if OneTick r.first r.stride r.samples then Margin.one
    else Margin.nominal
  else Margin.blind

variable {r : Plan} {s p n d : Nat}

theorem rangeOf (shape : Feasible s p) :
    Tolerates (times s p n) d ↔ Basis s p n ∧ (d = 0 ∨ d = 1 ∧ OneTick s p n) := by
  constructor
  · intro ok
    refine ⟨ok.ideal.basis shape,?_⟩
    have low : d < 2 := by
      apply Nat.lt_of_not_ge
      intro large
      apply neverTwo (bits:=n) (ticks:=p*n)
      exact ⟨s,p,n,shape,Nat.le_refl _,Nat.le_refl _,
      fun a b i j hi hj => ok a b i j (by omega) (by omega)⟩
    have cases : d = 0 ∨ d = 1 := by omega
    rcases cases with rfl|rfl
    · exact Or.inl rfl
    exact Or.inr ⟨rfl,(slipped shape).mp ok⟩
  rintro ⟨valid,rfl|⟨rfl,ok⟩⟩
  · apply (universal shape).mpr
    intro x i le
    have a : delayed x i = level x := by
      funext t
      simp [delayed,show i=0 by omega]
    rw [a,valid.decode]
  exact (slipped shape).mpr ok

theorem Plan.rating : r.margin.covers d ↔ r.Correct d := by
  have exactRange : r.Correct d ↔ Tolerates r.selection (r.ref.slip d) :=
    ⟨fun ok => ok.resolves.tolerates,ofTolerates⟩
  rw [exactRange,selection,rangeOf r.shape,margin,Reference.slip]
  split <;> rename_i good
  · simp only [good,true_and]
    split
    · simp [Margin.covers]
    split <;> rename_i g <;> simp [Margin.covers,g] <;> omega
  simp [Margin.covers,good]

theorem Plan.best : r.margin.covers d ↔ r.Resolves d := by
  exact rating.trans complete.symm

end Pinwheel.Collective.Sensor
