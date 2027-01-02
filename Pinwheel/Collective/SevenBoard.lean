import Pinwheel.Collective.SevenForward
import Pinwheel.Collective.SevenEcho
import Pinwheel.Collective.SevenReturn

/-! An installed participant. Its program and count are fixed
before the first question. Two observed bits suffice to predict
every output and the retained decision from tick 2 until the last deadline. -/
namespace Pinwheel.Collective.Seven.Forward

open Program.StreamingReady
open Machine (tick ahead)

inductive Part
  | voter (role : Role) (x : Bool)
  | listener
  deriving DecidableEq

namespace Part

def image : Part → Program
  | .voter .pulse _ => Echo.code 7
  | .voter r _ => ⟨(Vector.replicate 64 .halt).set 0 (Echo.vote 7),1,Echo.wire (decide (r = .idle))⟩
  | .listener => ⟨(Vector.replicate 64 .halt).set 0 (Ballot.mk false false 18).row,1,{}⟩

def count : Part → BitVec 16
  | .voter _ false => 2
  | _ => 1

def answer (a b : Bool) : Part → Bool
  | .voter _ x => a && (x || b)
  | .listener => b

def doneAt (a b : Bool) : Part → Nat
  | .voter r x =>
    if !a then 12 else if !x && !b then 23
    else (if x then 14 else 25) + (if r = .pulse then 11 else 0)
  | .listener => if b then 25 else 23

def pull (a b : Bool) (t : Nat) : Part → Bool
  | .listener => false
  | .voter r x =>
    if (voter r x).doneAt a b ≤ t then decide (r = .idle)
    else x || decide (14 ≤ t)

def raw (a b : Bool) (k : Nat) : BitVec 2 :=
  if k = 9 ∧ a ∨ k = 20 ∧ b then 0 else 3

def ref (p : Part) (a b : Bool) : Nat → State 1
  | 0 => ahead 1 p.image p.count []
  | k+1 => tick p.image (ref p a b k) (raw a b k)

def Shape (p : Part) (a b : Bool) (k : Nat) (s : State 1) :=
  (s.phase = .waiting → (k = 9 ∨ k = 20) ∧ s.current.guard = test) ∧
  (s.current.isStream && s.current.cell.receive) = false ∧
  s.pins = Echo.wire (p.pull a b (k+2)) ∧
  (if k+2 < p.doneAt a b then s.phase.busy = true
    else s.phase = (if p.answer a b then .completed else .fault))

instance (p a b k s) : Decidable (Shape p a b k s) := by
  unfold Shape
  infer_instance

theorem listener_ok : ∀ a b, ∀ k : Fin 35,
    Shape listener a b k.val (ref listener a b k.val) := by
  decide +kernel

theorem table (p : Part) : ∀ a b, ∀ k : Fin 35,
    Shape p a b k.val (ref p a b k.val) := by
  cases p
  · rename_i r x
    cases r <;> cases x <;> decide +kernel
  exact listener_ok

def words (p : Part) : List (BitVec 64) :=
  (List.range p.image.length).map fun i => encode ((p.image.fetch i).getD .fault)

theorem bound (p : Part) : ∀ a b, p.doneAt a b ≤ 36 := by
  cases p
  · rename_i r x
    cases r <;> cases x <;> decide +kernel
  decide +kernel

end Part

end Pinwheel.Collective.Seven.Forward
