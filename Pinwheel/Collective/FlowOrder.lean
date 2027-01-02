import Pinwheel.Collective.FlowProgram

/-! An order invariant for a fixed public transcript. The order is
on the state of one participant, with ready between the two holds. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι : Type} {g : List ι} {s z : Pool ι}
  {w : List (Action ι)} {i : ι}

def level : Hold → Nat
  | .early => 0
  | .ready => 1
  | .late => 2

theorem monotone (f c d : Pair) (x y : Hold) (h : level x ≤ level y) :
    level (advance x f c d) ≤ level (advance y f c d) := by
  cases x <;> cases y <;> grind [advance,level]

theorem ordered_at (e : (run g s w).words = (run g z w).words) (h : level (s i) ≤ level (z i)) :
    level ((run g s w).finish i) ≤ level ((run g z w).finish i) := by
  induction w generalizing s z
  · exact h
  rename_i a w ih
  simp only [run,List.cons.injEq] at e ⊢
  apply ih e.2
  rw [step,step,e.1]
  exact monotone _ _ _ _ _ h

def bitState (b : Bool) := if b then Hold.ready else Hold.early

variable {n : Nat} {input : Fin (2^n) → Pool ι} {place : Fin n → ι}

def value (x : Fin (2^n)) (j : Fin n) := (BitVec.ofFin x).getLsbD j.val

def Flips (g : List ι) (w : List (Action ι)) (input : Fin (2^n) → Pool ι)
    (place : Fin n → ι) :=
  ∀ x j, input x (place j) = bitState (value x j) ∧
    (run g (input x) w).finish (place j) = bitState (!value x j)

theorem inverted (e : (run g s w).words = (run g z w).words)
    {a b : Bool} (p : s i = bitState a) (q : z i = bitState b)
    (r : (run g s w).finish i = bitState (!a))
    (l : (run g z w).finish i = bitState (!b)) : a = b := by
  have h := ordered_at e (i:=i)
  have k := ordered_at e.symm (i:=i)
  rw [p,q,r,l] at h k
  cases a <;> cases b <;> simp_all [bitState,level]

theorem Flips.disclose (p : Flips g w input place) :
    Function.Injective (fun x => (run g (input x) w).words) := by
  intro x y h
  suffices BitVec.ofFin x = BitVec.ofFin y from congrArg BitVec.toFin this
  apply BitVec.eq_of_getLsbD_eq
  intro j m
  let i : Fin n := ⟨j,m⟩
  exact inverted h (p x i).1 (p y i).1 (p x i).2 (p y i).2

end Pinwheel.Collective.Flow
