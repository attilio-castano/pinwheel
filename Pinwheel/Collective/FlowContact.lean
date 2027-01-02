import Pinwheel.Collective.DuplexWire

/-! Both pulse layouts reduce to the very same first available contact. A low
from the previous slot can last until one tick after the next eligible time. -/
namespace Pinwheel.Collective.Flow

open Duplex

def first (due : Nat) (level listen : Nat → Bool) : Nat :=
  ([4,5,6,7].find? fun j =>
    decide (due ≤ j) && level j && (listen j || decide (j ≤ due+1))).getD 0

def time : Inhibit.Mode → Nat
  | .live => 0
  | .early => 4
  | .late => 5

theorem overlap (m : Inhibit.Mode) (p a b z : Bool) :
    time (Inhibit.update m p a z) = first (time m)
      (fun j => (Inhibit.compareAt p a b z j).gate) (fun j => (Inhibit.compareAt p a b z j).drive) := by
  cases m <;> cases p <;> cases a <;> cases b <;> cases z <;> decide +kernel

theorem split (s : Phase) (f c d : Pair) :
    due (update s f c d) = first (due s) (gate f c) (drive d) := by
  rcases f with ⟨x,y⟩
  rcases c with ⟨l,r⟩
  rcases d with ⟨z,w⟩
  cases s <;> cases x <;> cases y <;> cases l <;> cases r <;> cases z <;> cases w <;> decide +kernel

inductive Hold where
  | ready | early | late
  deriving Repr, DecidableEq

def hold : Phase → Hold
  | .live => .ready
  | .a4 | .a5 => .early
  | .b6 | .b7 => .late

def compact (s : Inhibit.Mode) := if Inhibit.muted s then Hold.early else Hold.ready

/-- A new vote acts on ready listeners. An existing hold can be renewed by
either a vote or a separate marker. Renewal takes precedence over waking. -/
def advance (s : Hold) (f c d : Pair) : Hold :=
  match s with
  | .ready => if f.left && d.left then .early else if f.right && d.right then .late else .ready
  | .early => if f.left || c.left then .early else .ready
  | .late => if f.right || c.right then .late else .ready

def ordered (f c : Pair) := f.left || c.left || !f.right

theorem compact_step (m : Inhibit.Mode) (p a d : Bool) :
    compact (Inhibit.update m p a d) =
      advance (compact m) ⟨p && a,false⟩ ⟨p,false⟩ ⟨d,false⟩ := by
  cases m <;> cases p <;> cases a <;> cases d <;> decide +kernel

theorem ordered_iff (f c d : Pair) :
    (∀ s, hold (update s f c d) = advance (hold s) f c d) ↔ ordered f c = true := by
  constructor
  · intro h
    have t := h .a5
    simp [ordered,update,hold,advance] at t ⊢
    grind
  intro h s
  cases s <;> unfold ordered at h <;> grind [hold,update,advance]

theorem forget_iff (f c d : Pair) :
    (∀ s v, hold s = hold v → hold (update s f c d) = hold (update v f c d)) ↔
      ordered f c || d.right := by
  constructor
  · intro h
    have t := h .a4 .a5 rfl
    grind [ordered,hold,update]
  intro h s v e
  cases s <;> cases v <;> grind [ordered,hold,update]

end Pinwheel.Collective.Flow
