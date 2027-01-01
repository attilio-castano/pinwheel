import Pinwheel.Collective.FlowPolarity
import Pinwheel.Collective.ColorsRows

/-! Encode a reference bit and all comparisons with it. A program
either flips the reference or writes it conditionally on an inclusion. -/
namespace Pinwheel.Collective.Flow.Polarity

open Duplex Colors

variable {n : Nat} {k z : SetOf n} {a b : Bool}

def encodeRef (z : SetOf n) (a : Bool) : Option (Fin n) → Bool
  | none => a
  | some i => z i == a

def bank (n : Nat) := group (List.finRange n)

def packed (z : SetOf n) (a : Bool) := store (encodeRef z a)

abbrev Selection (n : Nat) := Option (SetOf n)

def choose : Selection n → Option (Fin n) → Bool
  | none => fun _ => false
  | some k => load k

def stepRef (z : SetOf n) (a : Bool) : Selection n → Bool
  | none => !a
  | some k => a || !outside z k

def execute (z : SetOf n) (a : Bool) (w : List (Selection n)) := w.foldl (stepRef z) a

def program (w : List (Selection n)) := w.flatMap (fun u => act (choose u))

variable {u : Selection n} {w : List (Selection n)}

theorem present (n : Nat) : Covers (bank n) := by
  rintro (_|j) <;> simp [bank,group]

theorem vote :
    yes (bank n) (encodeRef z a) (load k) = (a || outside z k) := by
  cases a <;> simp [yes,bank,group,load,encodeRef,outside,Function.comp_def]

theorem relative (z : SetOf n) (a c : Bool) :
    result (encodeRef z a) c = encodeRef z (a == c) := by
  funext j
  cases j with
  | none => rfl
  | some i => simp only [result,encodeRef]; cases a <;> cases c <;> cases z i <;> rfl

theorem run_one :
    apply (bank n) (encodeRef z a) (choose u) = encodeRef z (stepRef z a u) := by
  rw [apply,relative]
  congr 1
  cases u with
  | none =>
    have e : yes (bank n) (encodeRef z a) (choose none) = false := by simp [yes,choose]
    simp [e,stepRef]
  | some k => rw [choose,vote,stepRef]; cases a <;> cases outside z k <;> rfl

theorem change :
    Moves (group (bank n)) (packed z a) (act (choose u)) (packed z (stepRef z a u)) := by
  unfold packed
  rw [←run_one]
  exact move (present _)

theorem chain :
    Moves (group (bank n)) (packed z a) (program w) (packed z (execute z a w)) := by
  exact Moves.fold (step:=stepRef z) (compile:=fun u => act (choose u))
    (fun _ _ _ => change)

theorem length : (program w).length = 3*w.length := by
  simp [program,List.length_flatMap,List.map_const',List.sum_replicate_nat,act,Nat.mul_comm]

end Pinwheel.Collective.Flow.Polarity
