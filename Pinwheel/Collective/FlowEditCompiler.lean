import Pinwheel.Collective.FlowProgramTable

/-! Backend interface for the elimination algorithm. Only prove one edit
at an arbitrary state, and pay for that edit. The tape can be phase-sensitive. -/
namespace Pinwheel.Collective.Flow.InPlace

open Duplex Colors

variable {ι : Type} {n : Nat} {x : SetOf n} {f : SetOf n → SetOf n}

local instance compilerDec : DecidableEq (SetOf n) := equal

variable {g : List ι} {repr : SetOf n → Pool ι}
  {lower : Edit (SetOf n) → List (Action ι)} {price : Nat} {es : List (Edit (SetOf n))}

theorem program_ok (h : ∀ e z, Moves g (repr z) (lower e) (repr (edit z e))) :
    Moves g (repr x) ((edits f).flatMap lower) (repr (f x)) := by
  have r := Moves.fold (x:=x) (step:=edit) (l:=edits f) (embed:=repr) (compile:=lower)
    (g:=g) (fun e _ => h e)
  rw [edits,eliminate] at r
  · exact r
  exact fun j m => False.elim (m (enumerate j))

theorem word_cost (h : ∀ e, (lower e).length ≤ price) :
    (es.flatMap lower).length ≤ price*es.length := by
  induction es
  · simp
  rename_i e es ih
  rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
  have := h e
  omega

theorem program_cost (h : ∀ e, (lower e).length ≤ price) :
    ((edits f).flatMap lower).length ≤ price*2^n := by
  rw [edits,←Colors.size n]
  exact Nat.le_trans (word_cost h) (Nat.mul_le_mul_left _ budget)

end Pinwheel.Collective.Flow.InPlace
