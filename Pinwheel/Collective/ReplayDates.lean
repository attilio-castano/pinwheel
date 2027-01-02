import Pinwheel.Collective.BankPins
import Pinwheel.Collective.BankUnpack
import Pinwheel.Collective.FlowDateMex
import Pinwheel.Collective.ReplayCircuit
import Pinwheel.Collective.PassiveNets

/-! A certificate for one edited, loaded date program. The incoming wires
themselves are the operands. Producers come first, in dependency order.
The last device asks whether the previous producer has the requested date.
Time zero is acceptance of START. All cards use the same clock. -/
namespace Pinwheel.Collective.Replay.Dates

open Program.StreamingReady

structure Card (n : Nat) where
  words : List Nat
  count : Nat
  taps : Bank.Line (Fin n)
  date : Nat
  origin : Nat
  start : Nat
  offsets : List Nat
  doneAt : Nat
  inputs : Nat
  enables : Nat

variable {n : Nat}

namespace Card

variable (r : Card n)

def decode : Option Program := do
  let ⟨_, image⟩ ← (Bank.readImage r.words {}).toOption
  return image.program

-- Summary requires a successful decode, so this default is unreachable.
def program : Program := r.decode.getD ⟨Vector.replicate 64 .fault, 0, {}⟩

def raw (t : Nat) := BitVec.ofNat 2 (r.inputs >>> (2*t))
def pads (t : Nat) : Pins := ⟨0, BitVec.ofNat 3 (r.enables >>> (3*t))⟩

def phase (t : Nat) (s : State 1) :=
  if t = 0 then s.phase = .free else
  if t < r.doneAt then s.phase.busy = true else s.phase = .completed

end Card

structure Timing where
  period : Nat
  slack : Nat
  horizon : Nat
  answer : Bool

namespace Timing

variable (q : Timing) (data : Fin n → Card n)

def step := q.slack + 5
def width := q.period + q.slack

/-- A shared result may be sent to three later levels on different pads. -/
def drive (r : Card n) (t : Nat) (pin : Nat) :=
  match r.offsets[pin]? with
  | none => false
  | some delay =>
    let a := r.start + q.step * delay
    decide (a ≤ t ∧ t < a + q.width)

def mask (r : Card n) (t : Nat) : BitVec 3 :=
  BitVec.ofNat 3 ((q.drive r t 0).toNat + 2*(q.drive r t 1).toNat + 4*(q.drive r t 2).toNat)

def connect (x : Timeline (Fin n) Pins) (i : Fin n) (t : Nat) :=
  Bank.sample ⟨(data i).taps, []⟩ fun d j => x j (t-d)

theorem causal (x y : Timeline (Fin n) Pins) (t : Nat) (eq : Through t x y)
    (i : Fin n) : connect data x i t = connect data y i t := by
  apply congrArg (Bank.sample ⟨(data i).taps, []⟩)
  funext d j
  exact eq j _ (Nat.sub_le t d)

def board : Board (Fin n) where
  image i := (data i).program
  initial _ := { generation := 1, samplerFirst := 3, samplerSecond := 3 }
  host i t := { command := if t = 0 then 3 else 0, startCount := BitVec.ofNat 16 (data i).count,
                expectedGeneration := 1 }
  connect := connect data
  causal := causal data

def result (s : State 1) :=
  s.rx.count.val = 1 ∧ s.rx.peek = ⟨if q.answer then 1 else 0,0⟩ ∧
  s.rxProduced = 1 ∧ s.rxPopped = 0

def test (i : Fin n) (t : Nat) (s : State 1) :=
  let r := data i
  r.phase t s ∧ (r.pads t).enabled = q.mask r t ∧
    (t = q.horizon → if i.val + 1 = n then q.result s else s.rx.count.val = 0)

def trace : Trace (Fin n) :=
  ⟨fun i => (data i).raw, fun i => (data i).pads, q.test data⟩

def aligned (i : Fin n) (a : Bank.Tap (Fin n)) :=
  let source := data a.chip
  a.chip.val < i.val && match source.offsets[a.pin.val]? with
    | none => false
    | some off => (data i).origin == source.origin + (off+1)*q.step

/-- The last arrival belonging to the immediately preceding date sets
the error. There is no inherited error when a gate announces date zero. -/
def error (r : Card n) := r.start - (r.origin + q.period*r.date)

def latest (r : Card n) := r.taps.foldl (fun t a =>
  let p := data a.chip
  if p.date + 1 = r.date then max t (q.error p + a.delay) else t) 0

def parents (i : Fin n) := (data i).taps.map Bank.Tap.chip
def labels (i : Fin n) := (parents data i).map fun j => (data j).date

def producer (i : Fin n) :=
  let r := data i
  r.offsets.head? = some 0 ∧ r.offsets.length ≤ 3 ∧ r.offsets.Pairwise (· ≤ ·) ∧
  r.taps.all (q.aligned data i) = true ∧
  (if parents data i = [] then r.count = r.date + 1
   else r.count = 1 ∧ r.date = Flow.Date.mex (labels data i)) ∧
  q.latest data r ≤ q.slack ∧ r.start = r.origin + q.period*r.date + q.latest data r ∧
  r.doneAt = r.start + q.step * (r.offsets.getLast?.getD 0) + q.width

def reader (r : Card n) :=
  r.offsets = [] ∧ r.count = 1 ∧ r.start + 1 = r.origin + q.period*(r.date+1) ∧
  r.doneAt = r.start + 5 ∧ (r.raw r.start).getLsbD 0 = q.answer ∧
  r.taps.length = 1 ∧ r.taps.all (fun a => decide
    (a.chip.val+2 = n ∧ a.pin.val = 0 ∧ r.origin = (data a.chip).origin ∧
      q.answer = ((data a.chip).date != r.date))) = true

def drivers (i : Fin n) :=
  (data i).taps.map fun a => (a.chip, a.pin)

instance : Decidable (Netlist.Passive (drivers data)) := by
  refine @decidable_of_iff _ _ Netlist.passive_iff.symm ?_
  unfold Netlist.Consistent
  infer_instance

def Summary :=
  2 ≤ n ∧ 2*q.slack < q.period ∧ Netlist.Passive (drivers data) ∧
  ∀ i, let r := data i
    (drivers data i).Nodup ∧ r.decode.isSome = true ∧ r.count < 65536 ∧
    1 ≤ r.doneAt ∧ r.doneAt ≤ q.horizon ∧
    r.inputs < 2^(2*(q.horizon+1)) ∧ r.enables < 2^(3*(q.horizon+1)) ∧
    (if i.val + 1 = n then q.reader data r else q.producer data i)

def Checked := q.Summary data ∧ (board data).Certified (q.trace data) q.horizon

def Isolated :=
  ∀ i, ∀ t : Fin (q.horizon+1),
    let s := (board data).replay (q.trace data) i t
    s.pins = (data i).pads t ∧ q.test data i t s

def Wired :=
  ∀ i, ∀ t : Fin (q.horizon+1), connect data (q.trace data).pins i t = (data i).raw t

theorem check (info : q.Summary data) (ports : q.Isolated data) (wire : q.Wired data) :
    q.Checked data := by
  exact ⟨info,(board data).certify ports wire⟩

instance : Decidable (q.Wired data) := by
  unfold Wired
  infer_instance

instance : Decidable (q.Isolated data) := by
  unfold Isolated test Card.phase result
  infer_instance

instance : Decidable (q.Summary data) := by
  unfold Summary reader producer
  infer_instance

/-- The second listener hears the first reservation as well as all
original sources. Their order, pad numbers and propagation delays can differ. -/
def Reserves (i j : Fin n) :=
  i.val + 1 < n ∧ j.val + 1 < n ∧ parents data i ≠ [] ∧
  ∀ k, k ∈ parents data j ↔ k ∈ i :: parents data i

def FirstTwo (i j : Fin n) :=
  let a := (data i).date
  let b := (data j).date
  a < b ∧ a ∉ labels data i ∧ b ∉ labels data i ∧
    ∀ k < b, (k ∉ labels data i ↔ k = a)

theorem Checked.reserve {i j : Fin n} (h : q.Checked data) (w : Reserves data i j) :
    FirstTwo data i j := by
  obtain ⟨a,b,nonempty,link⟩ := w
  apply Flow.Date.reserve.mp
  have value (s : Fin n) (ok : s.val + 1 < n) (live : parents data s ≠ []) :
      Flow.Date.mex (labels data s) = (data s).date := by
    obtain ⟨_,_,_,_,_,_,_,stage⟩ := h.1.2.2.2 s
    rw [if_neg (Nat.ne_of_lt ok)] at stage
    obtain ⟨_,_,_,_,gate,_⟩ := stage
    rw [if_neg live] at gate
    exact gate.2.symm
  refine ⟨value i a nonempty,?_⟩
  have heard := (link i).mpr (List.mem_cons_self ..)
  refine (Flow.Date.mex_congr ?_).trans (value j b (List.ne_nil_of_mem heard))
  intro k
  change k ∈ (i :: parents data i).map (fun p => (data p).date) ↔ k ∈ labels data j
  simp only [labels,List.mem_map,link]

instance (i j : Fin n) : Decidable (Reserves data i j) := by
  unfold Reserves
  infer_instance

end Timing

end Pinwheel.Collective.Replay.Dates
