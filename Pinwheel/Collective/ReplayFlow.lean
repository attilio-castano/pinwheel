import Pinwheel.Collective.FlowReadback
import Pinwheel.Collective.PassiveNets
import Pinwheel.Collective.BankPins
import Pinwheel.Collective.ReplayCircuit
import Pinwheel.Program.StreamingBitTrace

/-! One instance of a passive Flow fabric. Start from the installed
programs at START acceptance, with no further commands or queue service.
Quote just pre-edge raw inputs, output enables, raw times of successful
polls and captures, completion and the returned bits. The kernel checks
all this information against the unique execution of the connected system. -/
namespace Pinwheel.Collective.Replay.Fabric

open Program.StreamingReady

structure Card (n : Nat) where
  script : Flow.Source.Script
  words : List Nat
  count : Nat
  wires : Bank.Pair (Fin n)
  doneAt : Nat
  inputs : Nat
  enables : Nat
  hits : Nat
  samples : Nat
  result : List Bool

variable {n : Nat}

namespace Card

variable (r : Card n)

/-- Every idle pin is released. The readback also checks the terminal. -/
def read := r.script.read r.words {}

def program : Program := r.read.getD ⟨Vector.replicate 64 .fault, 0, {}⟩
def raw (t : Nat) := BitVec.ofNat 2 (r.inputs >>> (2*t))
def pads (t : Nat) : Pins := ⟨0, BitVec.ofNat 3 (r.enables >>> (3*t))⟩

def queued (s : State 1) : List Bool :=
  match s.rx.count.val with
  | 0 => []
  | 1 => s.rx.peek.rxBits
  | _ => s.rx.peek.rxBits ++ (s.rx.tick none true).peek.rxBits

def phase (t : Nat) (s : State 1) :=
  if t = 0 then s.phase = .free else
  if t < r.doneAt then s.phase.busy = true else s.phase = .completed

def marked (mask t : Nat) : Bool := decide (2 ≤ t) && mask.testBit (t-2)

def test (k t : Nat) (s : State 1) :=
  r.phase t s ∧
  (s.phase == .waiting && s.waitReady) = marked r.hits t ∧
  s.captures = marked r.samples t ∧
  (t = k → s.rxUsed = 0 ∧ s.rxPopped = 0 ∧ s.rxProduced.toNat = r.result.length ∧
    queued s = r.result)

end Card

variable (data : Fin n → Card n)

def connect (x : Timeline (Fin n) Pins) (i : Fin n) (t : Nat) :=
  Bank.sample (data i).wires fun d j => x j (t-d)

theorem causal (x y : Timeline (Fin n) Pins) (t : Nat) (eq : Through t x y)
    (i : Fin n) : connect data x i t = connect data y i t := by
  apply congrArg (Bank.sample (data i).wires)
  funext d j
  exact eq j _ (Nat.sub_le t d)

def board : Board (Fin n) where
  image i := (data i).program
  initial _ := { generation := 1, samplerFirst := 3, samplerSecond := 3 }
  host i t := { command := if t = 0 then 3 else 0, startCount := BitVec.ofNat 16 (data i).count,
                expectedGeneration := 1 }
  connect := connect data
  causal := causal data

def drivers (p : Fin n × Bool) :=
  let w := (data p.1).wires
  (if p.2 then w.y else w.x).map fun a => (a.chip, a.pin)

local instance decideInputs (p : Fin n × Bool → Prop)
    [Decidable (∀ i b, p (i,b))] : Decidable (∀ ib, p ib) :=
  decidable_of_iff _ Prod.forall.symm

instance : Decidable (Netlist.Passive (drivers data)) := by
  refine @decidable_of_iff _ _ Netlist.passive_iff.symm ?_
  unfold Netlist.Consistent
  infer_instance

variable (k : Nat)

def trace : Trace (Fin n) :=
  ⟨fun i => (data i).raw, fun i => (data i).pads, fun i => (data i).test k⟩

def Summary :=
  0 < n ∧ Netlist.Passive (drivers data) ∧
  ∀ i, let r := data i
    (drivers data (i, false)).Nodup ∧ (drivers data (i, true)).Nodup ∧
    r.read.isSome = true ∧ r.count < 65536 ∧ 1 ≤ r.doneAt ∧ r.doneAt ≤ k ∧
    r.inputs < 2^(2*(k+1)) ∧ r.enables < 2^(3*(k+1)) ∧
    r.hits < 2^(k-1) ∧ r.samples < 2^(k-1) ∧ r.result.length ≤ 64

def Checked := Summary data k ∧ (board data).Certified (trace data k) k

def Isolated :=
  ∀ i, ∀ t : Fin (k+1),
    let s := (board data).replay (trace data k) i t
    s.pins = (data i).pads t ∧ (data i).test k t s

def Wired :=
  ∀ i, ∀ t : Fin (k+1), connect data (trace data k).pins i t = (data i).raw t

theorem check (info : Summary data k) (ports : Isolated data k) (wire : Wired data k) :
    Checked data k := by
  exact ⟨info, (board data).certify ports wire⟩

instance : Decidable (Wired data k) := by
  unfold Wired
  infer_instance

instance : Decidable (Isolated data k) := by
  unfold Isolated Card.test Card.phase
  infer_instance

instance : Decidable (Summary data k) := by
  unfold Summary
  infer_instance

theorem installed (proof : Checked data k) (i : Fin n) :
    (data i).script.read (data i).words {} = some ((board data).image i) := by
  have present := (proof.1.2.2 i).2.2.1
  change (data i).read = some (data i).program
  unfold Card.program
  cases h : (data i).read
  · simp [h] at present
  rfl

end Pinwheel.Collective.Replay.Fabric
