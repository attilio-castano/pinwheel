import Pinwheel.Collective.ValuationLimit

/-! The only obstruction modulo two is the valuation equation when there is a row. -/
namespace Pinwheel.Collective.Valuation

open Assignment (Plan score evaluate)
variable {α : Type} {xs ys zs : List Nat} {bs cs : List Bool} {ms : List (List Bool)}
  {d k n x y a b i j : Nat}

open Standings (odd)

def total : Gauge Nat where
  plus := Nat.add
  value := id
  assoc := Nat.add_assoc
  comm := Nat.add_comm
  cancel := Nat.add_right_cancel
  linear _ _ := rfl

theorem parityAdd (x y : Nat) : odd (x+y) = (odd x ^^ odd y) := by
  apply Bool.eq_iff_iff.mpr
  simp [odd]
  omega

def parity : Gauge Bool where
  plus := Bool.xor
  value := odd
  assoc := Bool.xor_assoc
  comm := Bool.xor_comm
  cancel := fun {a b c} h => by cases a <;> cases b <;> cases c <;> simp_all
  linear := parityAdd

variable {f : List Nat → Bool}

theorem slopes : Steps parity k d f := by
  intro i j _ x _ _
  let a := f (axis i j d x)
  let b := f (axis i j d (x+1))
  refine ⟨a ^^ b,?_⟩
  change b = (a ^^ odd (a ^^ b).toNat)
  cases a <;> cases b <;> rfl

theorem initial (u : 1 ≤ k) : ∃ n ≤ k, f (flat 1 k) = parity.value n := by
  cases e : f (flat 1 k)
  · exact ⟨0,Nat.zero_le _,rfl⟩
  · exact ⟨1,u,rfl⟩

theorem parityTest (a : 1 ≤ d) (b : 1 ≤ k) :
    Computes parity k d f ↔ Modular parity k d f := by
  exact ⟨Computes.modular,fun v => synthesis a v slopes (initial b)⟩

theorem integerTest {t : List Nat → Nat} (a : 1 ≤ d) : Computes total k d t ↔
    Modular total k d t ∧ Steps total k d t ∧ t (flat 1 k) ≤ k := by
  rw [characterize a]
  simp [total]

end Pinwheel.Collective.Valuation
