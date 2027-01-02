import Pinwheel.Collective.BankUnpack

/-! Translation validation for Flow. Read actual machine words through the
existing verified compiler. Compare the resulting phases and pin effects
with a literal quotation of the source. No field offsets in this layer.
The execution and connected-wire claims live in ReplayFlow. -/
namespace Pinwheel.Collective.Flow

open Program.StreamingReady

namespace Source

/-- Character zero is pin zero. Omitted pins are released or ignored. -/
def pattern {n : Nat} (s : String) (bits mask : BitVec n) : Bool :=
  let pins := s.toList
  decide (pins.length ≤ n) && (List.range n).all fun i =>
    let c := pins[i]?.getD '-'
    let v := bits.getLsbD i
    let e := mask.getLsbD i
    if c == '-' then !e && !v
    else e && c == (if v then '1' else '0')

def drive (s : String) (pins : Pins) := pattern s pins.levels pins.enabled

def poll (s : String) (within : Option Nat) (g : Guard) : Bool :=
  pattern s g.expected g.mask &&
    within == (match g.limit with
      | .unbounded => none
      | .misses m => some (m.val+1))

structure Beat where
  period : Nat
  atTick : Nat
  pins : String × String := ("", "")
  sample : Option Nat := none
  send : Option Nat := none
  drain : Bool := false
  invert : Bool := false
  test : Option String := none
  within : Option Nat := none
  last : Option (String × String) := none

inductive Step
  | hold (ticks : Nat) (pins : String) (change : Option (Nat × String))
  | wait (pattern pins : String) (within : Option Nat)
  | every (beat : Beat)

structure Script where
  steps : List Step
  idle : String := ""
  fault : Bool := false

def Beat.agrees (b : Beat) (c : Cell) (guard : Option Guard) : Bool :=
  let final := b.last.getD b.pins
  let first := c.lowDuration.val + 1 + guard.isSome.toNat
  b.atTick == first && b.period == first + c.highDuration.val + 2 &&
  drive b.pins.1 c.lowPins && drive b.pins.2 c.highPins &&
  drive final.1 (c.basePins false true) && drive final.2 (c.basePins true true) &&
  (c.lowPins.levels &&& c.lastLowLevels) == 0 &&
  (c.highPins.levels &&& c.lastHighLevels) == 0 &&
  (c.lowPins.enabled &&& c.lastLowEnabled) == 0 &&
  (c.highPins.enabled &&& c.lastHighEnabled) == 0 &&
  b.send.isSome == c.transmit && b.send.getD 0 == c.txOutput.val &&
  b.sample.isSome == c.receive && b.sample.getD 0 == c.rxInput.val &&
  b.drain == c.txEnableMode && b.invert == c.txInvert &&
  (c.transmit || (!b.drain && !b.invert)) &&
  match b.test, guard with
  | none, none => b.within.isNone
  | some s, some g => poll s b.within g
  | _, _ => false

/-- A constant hold may span several rows. Demand the minimum number
and the exact sum. Their invisible phase boundaries may differ. -/
def Step.size : Step → Nat
  | .hold t _ none => (t + 513) / 514
  | _ => 1

def duration (c : Cell) := c.lowDuration.val + c.highDuration.val + 4

def Step.agrees : Step → List Instruction → Bool
  | .hold t z none, rows =>
      !rows.isEmpty && rows.all (fun
        | .pulse c => drive z c.lowPins && drive z c.highPins
        | _ => false) && (rows.map fun op => duration op.cell).sum == t
  | .hold t z (some (atTick, next)), [.pulse c] =>
      t == duration c && atTick == c.lowDuration.val + 2 &&
        drive z c.lowPins && drive next c.highPins
  | .wait s z within, [.driveWait pins g] => drive z pins && poll s within g
  | .every b, [.stream c g] => b.agrees c g
  | _, _ => false

def agrees (fault : Bool) : List Step → List Instruction → Bool
  | [], tail => tail == [if fault then .fault else .halt]
  | x::xs, ops => x.agrees (ops.take x.size) && agrees fault xs (ops.drop x.size)

def Script.read (s : Script) (words : List Nat) (idle : Pins) : Option Program := do
  let ⟨ops, image⟩ ← (Bank.readImage words idle).toOption
  guard (drive s.idle idle && agrees s.fault s.steps ops)
  return image.program

theorem checked {s : Script} {words : List Nat} {idle : Pins} {p : Program}
    (ok : s.read words idle = some p) :
    let ops := p.memory.toList.take p.length
    p.idle = idle ∧ drive s.idle idle = true ∧ agrees s.fault s.steps ops = true ∧
      Supported ops ∧ (ops.map fun op => (encode op).toNat) = words := by
  unfold Script.read at ok
  cases h : Bank.readImage words idle
  · simp [h, Except.toOption] at ok
  rename_i entry
  obtain ⟨source, image⟩ := entry
  simp [h, Except.toOption, guard] at ok
  split at ok
  · simp at ok
    subst p
    rename_i valid
    rw [image.installed]
    refine ⟨rfl, valid.1, valid.2, image.sourceValid, ?_⟩
    unfold Bank.readImage at h
    cases read : words.mapM Bank.unpack
    · simp [read, bind, Except.bind] at h
    rename_i rows
    cases build : compile rows idle
    · simp [read, build, bind, Except.bind] at h
    rename_i im
    simp [read, build, bind, Except.bind] at h
    split at h
    · rename_i eq
      cases h
      simpa [image.wordsEqual, Function.comp_def] using eq
    contradiction
  · contradiction

end Source
end Pinwheel.Collective.Flow
