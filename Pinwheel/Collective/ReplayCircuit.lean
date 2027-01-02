import Pinwheel.Program.StreamingReadyExecution

/-! Replay the devices in isolation, then check the connections.
The cut runs through output registers. Wiring may feed a device
back into itself, including with zero delay. Tick t uses pre-edge
pins and determines the state at t + 1. -/
namespace Pinwheel.Collective.Replay

open Program.StreamingReady

abbrev Timeline (I X : Type) := I → Nat → X

def Through {I X : Type} (k : Nat) (x y : Timeline I X) :=
  ∀ i t, t ≤ k → x i t = y i t

structure Board (I : Type) where
  image : I → Program
  initial : I → State 1
  host : Timeline I Input
  connect : Timeline I Pins → Timeline I (BitVec 2)
  causal : ∀ x y t, Through t x y → ∀ i, connect x i t = connect y i t

structure Trace (I : Type) where
  raw : Timeline I (BitVec 2)
  pins : Timeline I Pins
  test : I → Nat → State 1 → Prop

variable {I : Type}

def drives (x : Timeline I (State 1)) : Timeline I Pins := fun i t => (x i t).pins

namespace Board
variable (c : Board I)

def advance (i : I) (t : Nat) (sample : BitVec 2) (s : State 1) :=
  step (c.image i) { c.host i t with rawInputs := sample } s

structure Run (k : Nat) (x : Timeline I (State 1)) : Prop where
  beginAt : ∀ i, x i 0 = c.initial i
  next : ∀ i t, t < k → x i (t+1) = c.advance i t (c.connect (drives x) i t) (x i t)

def replay (r : Trace I) (i : I) : Nat → State 1
  | 0 => c.initial i
  | t+1 => c.advance i t (r.raw i t) (replay r i t)

def Observed (r : Trace I) (k : Nat) (x : Timeline I (State 1)) :=
  Through k (drives x) r.pins ∧ Through k (c.connect (drives x)) r.raw ∧
  ∀ i t, t ≤ k → r.test i t (x i t)

def Certified (r : Trace I) (k : Nat) :=
  (∃ x, c.Run k x) ∧
  (∀ x y, c.Run k x → c.Run k y → Through k x y) ∧
  ∀ x, c.Run k x → c.Observed r k x

theorem unique {k x y} (a : c.Run k x) (b : c.Run k y) : Through k x y := by
  intro i t ht
  induction t using Nat.strongRecOn generalizing i
  rename_i t ih
  cases t
  · rw [a.beginAt,b.beginAt]
  rename_i t
  have pre : Through t x y := fun j u hu => ih u (by omega) j (by omega)
  have eq : Through t (drives x) (drives y) := fun j u hu => congrArg State.pins (pre j u hu)
  rw [a.next _ _ ht,b.next _ _ ht,c.causal _ _ _ eq,pre i t (Nat.le_refl _)]

theorem certify {r : Trace I} {k : Nat}
    (isolated : ∀ i, ∀ t : Fin (k+1),
      (c.replay r i t).pins = r.pins i t ∧ r.test i t (c.replay r i t))
    (wired : ∀ i, ∀ t : Fin (k+1), c.connect r.pins i t = r.raw i t) :
    c.Certified r k := by
  have pads : Through k (drives (c.replay r)) r.pins := fun i t ht =>
    (isolated i ⟨t,Nat.lt_succ_of_le ht⟩).1
  have raw : Through k (c.connect (drives (c.replay r))) r.raw := by
    intro i t ht
    rw [c.causal _ r.pins t (fun j u le => pads j u (Nat.le_trans le ht)),
      wired i ⟨t,Nat.lt_succ_of_le ht⟩]
  have ok : c.Run k (c.replay r) := by
    refine ⟨fun _ => rfl,?_⟩
    intro i t lt
    rw [replay,raw i t (Nat.le_of_lt lt)]
  refine ⟨⟨_,ok⟩,fun _ _ => c.unique,?_⟩
  intro x run
  have same := c.unique run ok
  have pins : Through k (drives x) r.pins := fun i t ht =>
    (congrArg State.pins (same i t ht)).trans (pads i t ht)
  refine ⟨pins,?_,?_⟩
  · intro i t ht
    exact (c.causal _ _ t (fun j u hu => pins j u (Nat.le_trans hu ht)) i).trans
      (wired i ⟨t,Nat.lt_succ_of_le ht⟩)
  intro i t ht
  rw [same i t ht]
  exact (isolated i ⟨t,Nat.lt_succ_of_le ht⟩).2

end Board

end Pinwheel.Collective.Replay
