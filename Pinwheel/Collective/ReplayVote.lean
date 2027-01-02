import Pinwheel.Collective.ReplayCircuit
import Pinwheel.Collective.SevenClosed
import Pinwheel.Collective.SevenEcho

/-! Exact timing edits to the two-bus vote. Only output zero of
the first seven devices is connected. At the faulty location
an external waveform replaces that output completely. -/
namespace Pinwheel.Collective.Replay

open Program.StreamingReady Seven

inductive Style
  | simple | resident | shortened
  deriving DecidableEq

structure Setup where
  votes : Nat
  style : Style
  low : Nat
  fault : Nat
  wave : String
  lag : Nat
  late : Nat
  listen : Bool

namespace Setup

variable (q : Setup)

abbrev Port := Fin (7 + q.listen.toNat)

def driver (j : Participant) : q.Port := ⟨j.val, Nat.lt_add_right _ j.isLt⟩

def proposal (i : q.Port) : Bool := q.votes.testBit i.val

def image (i : q.Port) : Program :=
  let d := q.low
  let k := Fin.ofNat 256 (d-1)
  if i.val = 7 then Pipeline.image (Ballot.mk false false (Fin.ofNat 256 (2*d+2))).row
  else match q.style with
  | .simple => Pipeline.image (Ballot.mk (q.proposal i) true k).row
  | .resident => Echo.code k
  | .shortened => Pipeline.image (Echo.vote k)

def count (i : q.Port) : BitVec 16 :=
  if i.val = 7 ∨ q.style = .simple ∨ q.proposal i then 1 else 2

def before (j : Participant) := decide (j.val + 1 = q.fault ∧ q.wave = "1")

def action (t : Nat) := if q.wave = "1" then true else q.wave.toList[t]? == some '1'

def tap (x : Timeline q.Port Pins) (i : q.Port) (t : Nat) (j : Participant) :=
  if j.val + 1 = q.fault then
    if i.val + 1 = q.late then
      if t = 0 then q.before j else q.action (t-1)
    else q.action t
  else (x (q.driver j) (t-q.lag)).enabled[0]

def connect (x : Timeline q.Port Pins) (i : q.Port) (t : Nat) :=
  Election.lineBits (q.tap x i t)

theorem causalTap (x y : Timeline q.Port Pins) (t : Nat) (eq : Through t x y)
    (i : q.Port) : q.connect x i t = q.connect y i t := by
  apply congrArg Election.lineBits
  funext j
  simp only [tap,eq (q.driver j) _ (Nat.sub_le t q.lag)]

def board : Board q.Port where
  image := q.image
  initial _ := { generation := 1, samplerFirst := Election.lineBits q.before,
                 samplerSecond := Election.lineBits q.before }
  host i t := { command := if t = 0 then 3 else 0, startCount := q.count i,
                expectedGeneration := 1 }
  connect := q.connect
  causal := causalTap q

def horizon := if q.style = .simple then q.low + 6 else 3*q.low + 12

def contacts := if q.style = .simple then [q.low+1] else [q.low+1,2*q.low+4]

def Allowed :=
  q.low ≥ 1 ∧ q.low ≤ 12 ∧ q.lag ≤ 12 ∧ q.votes < 128 ∧ q.fault ≤ 7 ∧
  (q.late = 0 ∨ (q.fault ≠ 0 ∧ q.late ≤ 7 ∧ q.late ≠ q.fault)) ∧
  (q.style = .simple → q.listen = false) ∧ q.wave ≠ "" ∧
  q.wave.toList.all (fun ch => ch == '0' || ch == '1') = true

end Setup

/-- One row in a digital receipt. Rightmost group holds tick zero.
The chip whose output is replaced runs as a disconnected reference.
Its phase conveys no vote. -/
structure Row where
  load : List Nat
  inputs : Nat
  enables : Nat
  contacts : List (BitVec 2)
  doneAt : Nat
  answer : Option Bool

def Row.raw (r : Row) (t : Nat) := BitVec.ofNat 2 (r.inputs >>> (2*t))
def Row.pads (r : Row) (t : Nat) : Pins := ⟨0,BitVec.ofNat 3 (r.enables >>> (3*t))⟩

def Row.phase (r : Row) (t : Nat) (s : State 1) :=
  if t = 0 then s.phase = .free else
  if t < r.doneAt then s.phase.busy = true else
  match r.answer with
  | some b => s.phase = (if b then .completed else .fault)
  | none => s.phase = .completed ∨ s.phase = .fault

namespace Setup
variable (q : Setup) (data : q.Port → Row)

def trace : Trace q.Port :=
  ⟨fun i => (data i).raw, fun i => (data i).pads, fun i => (data i).phase⟩

def load (i : q.Port) : List Nat :=
  let p := q.image i
  [p.idle.levels.toNat,p.idle.enabled.toNat,(q.count i).toNat] ++
    (List.range p.length).map fun j => (encode ((p.fetch j).getD .fault)).toNat

def Summary :=
  q.Allowed ∧ ∀ i, let r := data i
    r.load = q.load i ∧ r.contacts = q.contacts.map r.raw ∧
    1 ≤ r.doneAt ∧ r.doneAt ≤ q.horizon ∧ (r.answer = none ↔ i.val + 1 = q.fault)

def Checked := q.Summary data ∧ q.board.Certified (q.trace data) q.horizon

def Isolated :=
  ∀ i, ∀ t : Fin (q.horizon+1),
    let s := q.board.replay (q.trace data) i t
    s.pins = (data i).pads t ∧ (data i).phase t s

def Wired :=
  ∀ i, ∀ t : Fin (q.horizon+1), q.connect (q.trace data).pins i t = (data i).raw t

instance (r : Row) (t s) : Decidable (r.phase t s) := by
  unfold Row.phase
  cases r.answer <;> infer_instance

instance : Decidable (q.Summary data) := by
  unfold Summary Allowed
  infer_instance

instance : Decidable (q.Isolated data) := by
  unfold Isolated
  infer_instance

instance : Decidable (q.Wired data) := by
  unfold Wired
  infer_instance

theorem check (info : q.Summary data) (ports : q.Isolated data) (wire : q.Wired data) :
    q.Checked data := by
  exact ⟨info,q.board.certify ports wire⟩

end Setup

end Pinwheel.Collective.Replay
