import Pinwheel.Collective.Preloaded

/-! Programs for the raw, four-clock comparison. The two senders run
one common image. Parameters lt and eq choose the result at a smaller
operand and at a tie. -/
namespace Pinwheel.Collective.Comparison

open Program.StreamingReady
open Pipeline

def sink (mask : BitVec 3) : Pins := {enabled := mask}

def level (b : Bool) : Pins := sink (if b then 0 else 1)

def launch : Instruction := .driveWait (sink 7) {mask := 1}

def data (lt : Bool) : Cell :=
  {lowPins := level lt, highPins := sink 1, highDuration := 1, transmit := true, txEnableMode := true}

def ask (eq : Bool) : Cell :=
  {lowPins := sink 2, highPins := sink (if eq then 0 else 2), highDuration := 5}

def flush : Cell := {lowPins := sink 4, highPins := sink 4, highDuration := 2}

def senderCode (lt eq : Bool) : List Instruction :=
  [launch, .stream (data lt) none, .pulse (ask eq), .pulse flush, .halt]

def flag : Instruction := .stream {} (some {mask := 3, expected := 1})

def gate : Instruction := .driveWait (sink 1) {mask := 3, expected := 2}

def sample : Instruction := .stream {receive := true} none

def latchCode : List Instruction := [flag, .halt]

def readerCode : List Instruction := [gate, sample, .halt]

theorem supported : ∀ lt eq, Supported (senderCode lt eq) := by decide +kernel

def sender (lt eq : Bool) : Compiled (senderCode lt eq) (sink 7) :=
  ⟨(senderCode lt eq).map encode, supported lt eq, rfl⟩

def latch : Compiled latchCode (sink 1) :=
  ⟨latchCode.map encode, by decide +kernel, rfl⟩

def detector : Compiled readerCode (sink 0) :=
  ⟨readerCode.map encode, by decide +kernel, rfl⟩

theorem programs :
    latch.words = [0x401c000000000001, 2] ∧
    detector.words = [0x002c000000400004, 0x800000001, 2] ∧
    ∀ lt eq, (sender lt eq).words =
      [0x0004000001c00004, if lt then 0x80410000801 else 0x80410400801,
        if eq then 0x802800 else 0x20802800, 0x41001000, 2] := by decide +kernel

/-- Pre-edge pin history. -/
def Emits (h : Execution a p) : Nat → List Pins → Prop
  | _, [] => True
  | t, pin :: pins => (h.state t).pins = pin ∧ Emits h (t + 1) pins

variable {a t : Nat} {p : Program} {h : Execution a p} {xs ys : List Pins}

theorem Emits.append (head : Emits h t xs) (tail : Emits h (t + xs.length) ys) :
    Emits h t (xs ++ ys) := by
  induction xs generalizing t
  · exact tail
  rename_i x xs ih
  refine ⟨head.1, ih head.2 ?_⟩
  simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using tail

theorem Emits.get (out : Emits h t xs) (i : Nat) (lt : i < xs.length) :
    (h.state (t + i)).pins = xs[i] := by
  induction xs generalizing t i
  · simp at lt
  rename_i x xs ih
  cases i
  · exact out.1
  rename_i k
  rw [show t + (k + 1) = t + 1 + k by omega]
  exact ih out.2 k (Nat.lt_of_succ_lt_succ lt)

end Pinwheel.Collective.Comparison
