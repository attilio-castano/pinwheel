import Pinwheel.Collective.FlowReturnReach

/-! The cheapest exact table summary, measured in fixed bits before the requests. -/
namespace Pinwheel.Collective.Flow.Return

namespace Edit
open Observe

variable {x y : Roster} {a : Fin 16} {b : Nat}

def oneBit (s : Bool) : Fin 2 := ⟨s.toNat,Bool.toNat_lt _⟩

def constant (a : Fin 16) := a = 0 ∨ a = 15

instance (a : Fin 16) : Decidable (constant a) := inferInstanceAs (Decidable (a = 0 ∨ a = 15))

def represent : Fin 4 → Fin 8
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | _ => 0

theorem atMost : ∀ i : Fin 8, Search.crew i.val < 4 := by
  decide +kernel

theorem trivial_row : ∀ q, constant q → ∀ i j, readRow i q = readRow j q := by
  decide +kernel

def rowFor (q : Fin 16) (k : Fin 2) : Fin 8 :=
  ((List.finRange 8).find? fun i => oneBit (readRow i q) == k).getD 0

theorem range : ∀ q, ¬constant q → ∀ k,
    oneBit (readRow (rowFor q k) q) = k := by
  decide +kernel

def fixedOne (h : constant a) : Classes (duty a) 1 := by
  refine ⟨fun _ => 0,fun _ => 0,by decide +kernel,?_⟩
  exact fun i j => ⟨fun _ _ => trivial_row a h i j, fun _ => rfl⟩

def fixedTwo (h : ¬constant a) : Classes (duty a) 2 := by
  refine ⟨fun i => oneBit (readRow i a),rowFor a,range a h,?_⟩
  intro i j
  simp only [duty,forall_const]
  cases readRow i a <;> cases readRow j a <;> decide

def who (i : Fin 8) : Fin 4 := ⟨_,atMost i⟩
def watch (q : Fin 16) (i : Fin 8) (_ : Unit) := dates i q

/-- Decide between two late questions, asking about crew 0 or crew 1. -/
def eitherCrew (i : Fin 8) (q : Bool) := readRow i (if q then 2 else 1)
def group (i : Fin 8) : Fin 3 := if who i = 0 then 0 else if who i = 1 then 1 else 2

def allFour : Classes readRow 4 := by
  refine ⟨who,represent,by decide +kernel,?_⟩
  exact fun i j => (Fin.ext_iff.trans (crew_eq i j).symm)

def three : Classes eitherCrew 3 := by
  exact ⟨group,fun j => represent (j.castLE (by decide)),by decide +kernel,by decide +kernel⟩

def timed (q : Fin 16) : Classes (watch q) 4 := by
  refine ⟨who,represent,by decide +kernel,?_⟩
  intro i j
  simp only [watch,dates,forall_const,Fin.ext_iff,who,Prod.mk.injEq,readRow]
  constructor
  · intro h
    simp [h]
  intro h
  omega

theorem fixedPrice :
    Nonempty (Summary address (duty a) b) ↔ (if constant a then 0 else 7) ≤ b := by
  by_cases h : constant a
  · rw [capacity (fixedOne h) (by decide) reach, if_pos h, Nat.one_pow]
    exact iff_of_true (Nat.two_pow_pos _) (Nat.zero_le _)
  rw [capacity (fixedTwo h) (by decide) reach, if_neg h]
  exact Nat.pow_le_pow_iff_right (by decide)

theorem twoQuestions : Nonempty (Summary address eitherCrew b) ↔ 12 ≤ b := by
  rw [capacity three (by decide) reach]
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro low
    have upper := Nat.pow_le_pow_right (n:=2) (by decide) (show b ≤ 11 by omega)
    exact (by decide : ¬3^7 ≤ 2^11) (Nat.le_trans h upper)
  exact fun l => Nat.le_trans (by decide : 3^7 ≤ 2^12) (Nat.pow_le_pow_right (by decide) l)

theorem anyQuestion : Nonempty (Summary address readRow b) ↔ 14 ≤ b := by
  rw [capacity allFour (by decide) reach, show 4^7 = 2^14 by decide]
  exact Nat.pow_le_pow_iff_right (by decide)

theorem withDate : Nonempty (Summary address (watch a) b) ↔ 14 ≤ b := by
  rw [capacity (timed a) (by decide) reach, show 4^7 = 2^14 by decide]
  exact Nat.pow_le_pow_iff_right (by decide)

end Edit

end Pinwheel.Collective.Flow.Return
