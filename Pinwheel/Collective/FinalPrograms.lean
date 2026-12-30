import Pinwheel.Collective.Sense
import Pinwheel.Collective.Span
import Pinwheel.Collective.Compatibility

/-! Four Pinwheel programs for each participant. A dedicated
sensor latches an uncovered need. The need transmitter sends
its veto after the data. A second sensor records just that bit. -/
namespace Pinwheel.Collective.Compatibility.Final

open Program.StreamingReady Comparison Pipeline

def pass : Instruction := .driveWait {} {}
def lowX : Guard := {mask := 1}
def lowY : Guard := {mask := 2}
def alert : Sensor := {guard := {mask := 3, expected := 3}, marker := 1}
def listen : Sensor := {guard := lowY, receive := true}

def tx (offer : Bool) : Cell :=
  {lowPins := held, highDuration := 1, transmit := true, txEnableMode := true, txInvert := offer}

def pulseAt (z : Fin 256) (mask : BitVec 3) : Cell :=
  {lowDuration := z, highPins := sink mask}

def offerCode : List Instruction :=
  [pass, .stream (tx true) none, .pulse (pulseAt 4 2), .pulse (pulseAt 0 1), .halt]
def needCode : List Instruction :=
  [.stream (tx false) none, pass, .driveWait {} lowX, .pulse (pulseAt 0 2), .halt]
def detectorCode : List Instruction :=
  [pass, pass, .driveWait {} lowY, alert.read, .halt]
def readerCode : List Instruction :=
  [pass, pass, pass, listen.read, .halt]

def offer : Compiled offerCode {} := ⟨offerCode.map encode, by decide +kernel, rfl⟩
def need : Compiled needCode {} := ⟨needCode.map encode, by decide +kernel, rfl⟩
def detector : Compiled detectorCode held := ⟨detectorCode.map encode, by decide +kernel, rfl⟩
def reader : Compiled readerCode {} := ⟨readerCode.map encode, by decide +kernel, rfl⟩

theorem words :
    offer.words = [4, 0xc0400400801, 0x20000020, 0x10000000, 2] ∧
    need.words = [0x80400400801, 4, 0x4000000000004, 0x20000000, 2] ∧
    detector.words = [4, 4, 0x8000000000004, 0x403c100000000001, 2] ∧
    reader.words = [4, 4, 4, 0x4008000800000001, 2] := by decide +kernel

abbrev O (a : Nat) := Execution a offer.program
abbrev N (a : Nat) := Execution a need.program
abbrev A (a : Nat) := Execution a detector.program
abbrev R (a : Nat) := Execution a reader.program

def body (i : Nat) := 338 + 4*i
def base (k : Nat) := 337 + 4*k
def final (k : Nat) := base k + 1
def sample (k : Nat) := final k + 6
def stop (k : Nat) := final k + 12

variable {a k : Nat} {p : Program} {h : Execution a p}
variable {o : O a} {n : N a} {d : A a} {r : R a}

def early (v : Bool) := if v then 93 else 91
def index (v : Bool) : BitVec 7 := if v then 1 else 0
def select (v : Bool) (u : Role) := if v then u == .supply else u == .need
def payload (v : Bool) (x : Local k) := List.ofFn (fun i => select v (x i))
def levelAt (v : Bool) (u : Role) := level (select v u ^^ v)

/-- Host assumptions at the core. Blocked TX until the scheduled
first bit, then timely acceptance of all the subsequent bits. -/
structure Feed (l : Ledger h) (v : Bool) (x : Local k) : Prop where
  fetch : Fetch (h.state 91) 0
  count : (h.state 91).remaining.toNat = k
  blocked : ∀ i, 92 ≤ i → i < 337 → (h.state i).phase = .boundary →
    (h.state i).canReserve = false
  fresh : (l.record 337).consumed = []
  supply : l.Supplied 337 4 [] (payload v x)

structure Sent (h : Execution a p) (v : Bool) (x : Local k) : Prop where
  lead : ∀ t, 94 ≤ t → t < 338 → (h.state t).pins = held
  slot : ∀ (i : Fin k) t, body i ≤ t → t < body i+3 → (h.state t).pins = levelAt v (x i)
  boundary : ∀ (i : Fin k), (h.state (body i+3)).pins = held
  fetch : Fetch (h.state (base k)) (index v + 1)

variable {v : Bool} {x : Local k} {l : Ledger h}

theorem symbols : ∀ (v last : Bool) (u : Role),
    Span.pins (tx v) last (select v u) =
    [levelAt v u, levelAt v u, levelAt v u, held] := by
  intro v last u
  cases v <;> cases last <;> cases u <;> rfl

private theorem initiate (cut : Fetch (h.state (early v)) (index v))
    (stream : p.fetch (index v).toNat = some (.stream (tx v) none))
    (count : (h.state (early v)).remaining.toNat = k) (pos : 0 < k) :
    Span.Ready (h.state (early v+1)) (tx v) k (index v) ∧ (h.state (early v+1)).pins = held := by
  have nz : (h.state (early v)).remaining ≠ 0#16 := by simp [BitVec.toNat_eq, count, Nat.ne_of_gt pos]
  rw [ticking h (by simp [cut.1, Phase.busy])]
  simp [Span.Ready, clock, engine, cut.1, cut.2, stream, count, nz, tx,
    Program.Streaming.Cell.basePins]

private theorem stall (feed : Feed l v x)
    (cut : Fetch (h.state (early v)) (index v))
    (stream : p.fetch (index v).toNat = some (.stream (tx v) none))
    (count : (h.state (early v)).remaining.toNat = k) (pos : 0 < k)
    (t : Nat) (lo : 94 ≤ t) (hi : t ≤ 337) :
    Span.Ready (h.state t) (tx v) k (index v) ∧ (h.state t).pins = held := by
  have bounds : 91 ≤ early v ∧ early v ≤ 93 := by cases v <;> decide
  have low : early v+1 ≤ t := by omega
  clear lo
  induction low
  · exact initiate cut stream count pos
  rename_i i bound ih
  obtain ⟨⟨ph, pc, op, rem⟩, pins⟩ := ih (by omega)
  change early v+1 ≤ i at bound
  have no := feed.blocked i (by omega) hi ph
  rw [ticking h (by simp [ph, Phase.busy])]
  simp [Span.Ready, clock, engine, ph, pc, op, rem, pins, no]

theorem Feed.sent (feed : Feed l v x)
    (cut : Fetch (h.state (early v)) (index v))
    (stream : p.fetch (index v).toNat = some (.stream (tx v) none))
    (count : (h.state (early v)).remaining.toNat = k) (pos : 0 < k) :
    Sent h v x ∧ (l.record (base k)).consumed = payload v x := by
  have head := stall feed cut stream count pos
  have pre : Span.Next (h.state 337) (tx v) (payload v x).length (index v) := by
    simpa [Span.Next, payload, Nat.ne_of_gt pos] using (head 337 (by decide) (by decide)).1
  obtain ⟨cells, used, after⟩ := Span.transmit l _ [] (by rfl) (by rfl) pre feed.fresh feed.supply
  have out (i : Fin k) : Emits h (body i)
      [levelAt v (x i), levelAt v (x i), levelAt v (x i), held] := by
    have data := cells i.val (by simp [payload])
    simpa [payload, symbols, body, show Span.size (tx v) = 4 from rfl, Nat.add_right_comm 337 _ 1] using data
  refine ⟨⟨fun t lo hi => (head t lo (by omega)).2, ?_,
    fun i => (out i).2.2.2.1, ?_⟩, ?_⟩
  · intro i t lo hi
    have h₀ := out i
    rcases (show t = body i ∨ t = body i+1 ∨ t = body i+2 by omega) with rfl | rfl | rfl
    · exact h₀.1
    · exact h₀.2.1
    exact h₀.2.2.1
  · simpa [Fetch, Span.Next, payload, base, show Span.size (tx v) = 4 from rfl] using after
  simpa [base, payload, show Span.size (tx v) = 4 from rfl] using used

theorem offers {log : Ledger o} (feed : Feed log true x) (pos : 0 < k) :
    Sent o true x := by
  have step := Pipeline.delay (f := 90) feed.fetch (x := {}) rfl
  exact (feed.sent step.fetch rfl (by rw [show early true = 90+3 from rfl, step.count]; exact feed.count) pos).1

theorem needs {log : Ledger n} (feed : Feed log false x) (pos : 0 < k) :
    Sent n false x :=
  (feed.sent feed.fetch rfl feed.count pos).1

/-- Eliminate slot indices from a raw-time question. Each raw
sample in a streaming region belongs to a body or to a boundary. -/
theorem splitTime {t : Nat} (lo : 338 ≤ t) (hi : t < final k) :
    ∃ i : Fin k, (body i ≤ t ∧ t < body i+3) ∨ t = body i+3 := by
  unfold final base at hi
  refine ⟨⟨(t-338)/4, by omega⟩, ?_⟩
  simp only [body]
  omega

theorem Sent.second (sent : Sent h v x) {t : Nat} (lo : 98 ≤ t) (hi : t < final k) :
    (h.state t).pins.enabled.getLsbD 1 = false := by
  by_cases early : t < 338
  · rw [sent.lead t (by omega) early]; rfl
  obtain ⟨i, ⟨a, b⟩ | rfl⟩ := splitTime (by omega) hi
  · rw [sent.slot i _ a b]
    unfold levelAt level
    split <;> rfl
  rw [sent.boundary i]
  rfl

theorem armA (start : Single d 91 0) (low : lowY.matches (d.input 94).rawInputs) :
    alert.Waiting (d.state 100) 3 := by
  have always : ∀ x : BitVec 2, Guard.matches {} x := by decide +kernel
  have next := start.skip (t := 90) (g := {}) rfl (always _)
  have next' := next.skip (t := 92) (g := {}) rfl (always _)
  have go := next'.skip (t := 94) rfl low
  exact (Sensor.arm (s := alert) go.cut rfl go.one go.empty).2.2

theorem armR (start : Single r 91 0) : listen.Waiting (r.state 100) 3 := by
  have always : ∀ x : BitVec 2, Guard.matches {} x := by decide +kernel
  have next := start.skip (t := 90) (g := {}) rfl (always _)
  have next' := next.skip (t := 92) (g := {}) rfl (always _)
  have go := next'.skip (t := 94) (g := {}) rfl (always _)
  exact (Sensor.arm (s := listen) go.cut rfl go.one go.empty).2.2

end Pinwheel.Collective.Compatibility.Final
