import Pinwheel.Collective.Duplex
import Pinwheel.Collective.FinalBudget
import Pinwheel.Collective.VetoWindow

/-! Three chips per participant. The host supplies two bits
per party at each coordinate (one per transmitter), plus
one dummy bit per participant for the entire transfer. -/
namespace Pinwheel.Collective.Compatibility.Vote

open Program.StreamingReady
open Comparison hiding payload
open Pipeline Final

def tx (offer : Bool) : Cell :=
  {lowPins := if offer then sink 4 else held, lowDuration := if offer then 0 else 1,
   highPins := if offer then {} else sink 4, highDuration := if offer then 1 else 0,
   transmit := true, txEnableMode := true, txInvert := offer}

def cover : Cell := {highDuration := 118, highPins := held}
def cue : Cell := {lowDuration := 120, highPins := held}
def vote := Sensor.duplex lowY 118 2
def alarm : Guard := {mask := 3, expected := 3}

def senderCode (v : Bool) : List Instruction :=
  [.stream (tx v) none, .pulse (if v then cover else cue), .halt]
def voterCode : List Instruction :=
  [.driveWait {} alarm, vote.read, .halt]

def sender (v : Bool) : Compiled (senderCode v) {} :=
  ⟨(senderCode v).map encode, by cases v <;> decide +kernel, rfl⟩
def voter : Compiled voterCode {} := ⟨voterCode.map encode, by decide +kernel, rfl⟩

abbrev Offer (a : Nat) := Execution a (sender true).program
abbrev Need (a : Nat) := Execution a (sender false).program
abbrev Voter (a : Nat) := Execution a voter.program

def strobe (k : Nat) := final k + 122
def credit (k : Nat) := max 340 (final k - 117)
def start (h k : Nat) := max (h+4) (credit k) + 118

variable {a k t : Nat} {p : Program} {q : Execution a p}
variable {x : Local k} {v : Bool}
variable {o : Offer a} {n : Need a} {r : Voter a}

theorem words :
    (sender true).words = [0xc0401000801, 0x1003b000, 2] ∧
    (sender false).words = [0x80440400009, 0x100003c0, 2] ∧
    voter.words = [0x3c000000000004, 0x4008080c200003b1, 2] := by decide +kernel

def header (v : Bool) := if v then sink 4 else held

def frame (v : Bool) (role : Role) :=
  let low := levelAt v role
  let masked := sink (low.enabled ||| 4)
  [if v then masked else low, low, if v then low else masked, header v]

structure Data (q : Execution a p) (v : Bool) (x : Local k) : Prop where
  lead : ∀ t, 92 ≤ t → t < 338 → (q.state t).pins = header v
  slot : ∀ i : Fin k, Emits q (body i) (frame v (x i))
  next : Fetch (q.state (base k)) 1

theorem encodes : ∀ v last u, Span.pins (tx v) last (select v u) = frame v u := by
  intro v last u
  cases v <;> cases last <;> cases u <;> rfl

private theorem shape (v : Bool) (last : Bool) :
    (tx v).basePins false last = header v := by
  cases v <;> cases last <;> rfl

theorem data {l : Ledger q} (input : Feed l v x)
    (row : p.fetch 0 = some (.stream (tx v) none)) (pos : 0 < k) :
    Data q v x ∧ (l.record (base k)).consumed = payload v x := by
  have hold (i : Nat) (lo : 92 ≤ i) (hi : i ≤ 337) :=
    Span.prime input.fetch row input.count pos input.blocked lo hi
  have pre : Span.Next (q.state 337) (tx v) (payload v x).length 0 := by
    simpa [Span.Next, payload, Nat.ne_of_gt pos] using (hold 337 (by decide) (by decide)).1
  have len : Span.size (tx v) = 4 := by cases v <;> rfl
  obtain ⟨cells, used, after⟩ := Span.transmit l _ [] rfl rfl pre input.fresh (by rw [len]; exact input.supply)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro t lo hi
    exact (hold t lo (by omega)).2.trans (shape v _)
  · intro i
    have out := cells i.val (by simp [payload])
    simpa [payload, encodes, body, len, Nat.add_right_comm 337 _ 1] using out
  · simpa [Fetch, Span.Next, payload, base, len] using after
  simpa [base, payload, len] using used

def openY (o : Offer a) (n : Need a) (t : Nat) :=
  Final.Group.high o t 2 && Final.Group.high n t 0 && Final.Group.high n t 2

theorem sources (send : Data o true x) (ask : Data n false x)
    (lo : 93 ≤ t) (hi : t < final k) :
    openY o n t ↔ ∃ j : Fin k, t = body j+1 ∧ x j = .need := by
  by_cases pre : t < 338
  · rw [openY, Final.Group.high, send.lead t (by omega) pre]
    have no : ¬∃ j : Fin k, t = body j+1 ∧ x j = .need := by
      rintro ⟨j, eq, _⟩; unfold body at eq; omega
    exact iff_of_false (by simp [header, sink]) no
  obtain ⟨i, row⟩ := splitTime (Nat.le_of_not_lt pre) hi
  obtain ⟨a, b, d, z, _⟩ := send.slot i
  obtain ⟨e, f, g, u, _⟩ := ask.slot i
  have idx : (∃ j : Fin k, t = body j+1 ∧ x j = .need) ↔ t = body i+1 ∧ x i = .need := by
    constructor
    · rintro ⟨j, hit, yes⟩
      have eq : j = i := Fin.ext (by unfold body at row hit; omega)
      exact eq ▸ And.intro hit yes
    exact fun h => ⟨i, h⟩
  rw [idx]
  unfold openY Final.Group.high
  have choices : ∀ z a : Nat, (a ≤ z ∧ z < a+3) ∨ z = a+3 →
      z = a ∨ z = a+1 ∨ z = a+2 ∨ z = a+3 := by intros; omega
  rcases choices _ _ row with rfl | rfl | rfl | rfl
  · rw [a, e]
    cases x i <;> simp [levelAt, level, sink, select]
  · rw [b, f]
    cases x i <;> simp [levelAt, level, sink, select]
  · rw [d, g]
    cases x i <;> simp [levelAt, level, sink, select]
  rw [z, u]
  simp [header, held, sink]

theorem reads (send : Data o true x) (j : Fin k)
    (near : Window.Near 1 (body j+1) t) :
    Final.Group.high o t 0 ↔ x j ≠ .supply := by
  obtain ⟨a, b, d, _⟩ := send.slot j
  unfold Window.Near at near
  unfold Final.Group.high
  have choices : t = body j ∨ t = body j+1 ∨ t = body j+2 := by omega
  rcases choices with rfl | rfl | rfl
  · rw [a]
    cases x j <;> decide
  · rw [b]
    cases x j <;> decide
  rw [d]
  cases x j <;> decide

theorem tailO (send : Data o true x) :
    Done o (final k+121) ∧ ∀ i, i ≤ 121 →
      (o.state (final k+i)).pins = if 2 ≤ i ∧ i ≤ 120 then held else {} := by
  obtain ⟨signal, cut⟩ := emitPulse send.next (cell := cover) rfl
  refine ⟨(halts cut rfl).2, ?_⟩
  intro i hi
  have sig : Emits o (final k)
      (List.replicate 2 (sink 0) ++ (List.replicate 119 held ++ [sink 0])) := signal
  have v := sig.get i (by simp; omega)
  rw [v]
  simp only [List.getElem_append, List.length_replicate, List.getElem_replicate,
    List.getElem_singleton]
  grind [sink]

theorem tailN (ask : Data n false x) :
    Done n (strobe k+1) ∧ ∀ i, i ≤ 123 →
      (n.state (final k+i)).pins = if i = 122 then held else {} := by
  obtain ⟨signal, cut⟩ := emitPulse ask.next (cell := cue) rfl
  refine ⟨(halts cut rfl).2, ?_⟩
  intro i hi
  have sig : Emits n (final k) (List.replicate 122 (sink 0) ++ [held, sink 0]) := signal
  rw [sig.get i (by simp; omega)]
  simp only [List.getElem_append, List.length_replicate, List.getElem_replicate,
    List.getElem_cons]
  grind [sink]

end Pinwheel.Collective.Compatibility.Vote
