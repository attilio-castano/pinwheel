import Pinwheel.Collective.FlowRaw

/-! The local transition admits independent changes of the two public signals. -/
namespace Pinwheel.Collective.Flow.Share

open Duplex

variable {s : Phase} {f c d : Pair} {a b x y : Level} {fine : Bool}

inductive Level where
  | absent | renew | answer
  deriving DecidableEq, Repr

open Level

def signal (v k : Bool) : Level :=
  if v then answer else if k then renew else absent

def project (fine : Bool) (s : Phase) := if fine then s else reduce s

def effect (fine : Bool) (s : Phase) (d : Pair) (a b : Level) :=
  project fine (update s ⟨a == answer,b == answer⟩ ⟨a == renew,b == renew⟩ d)

def Interval (p : Level → Prop) := p absent → p answer → p renew

theorem physical : effect fine s d (signal f.left c.left) (signal f.right c.right) =
    project fine (update s f c d) := by
  cases s <;> grind [effect,update,signal]

set_option maxHeartbeats 1200000 in
theorem rectangle : effect fine s d x y = effect fine s d a b ↔
    effect fine s d x b = effect fine s d a b ∧
    effect fine s d a y = effect fine s d a b := by
  cases s <;> grind [effect,update,project,reduce]

theorem left_interval :
    Interval (fun u => effect fine s d u b = effect fine s d a b) := by
  unfold Interval
  cases s <;> grind [effect,update,project,reduce]

theorem right_interval :
    Interval (fun u => effect fine s d a u = effect fine s d a b) := by
  unfold Interval
  cases s <;> grind [effect,update,project,reduce]

def busy (a b : Level) := off (effect false .a5 empty a b)

/-- Removing A renewal and adding a B vote can cancel when only readiness matters. -/
theorem hides : busy absent answer = busy renew absent ∧
    busy absent absent ≠ busy renew absent ∧
    effect false .a5 empty absent answer ≠ effect false .a5 empty renew absent := by
  decide +kernel

end Pinwheel.Collective.Flow.Share
