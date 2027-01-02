import Pinwheel.Collective.Span
import Pinwheel.Collective.CarryPins

/-! The same two data programs for every operand length.
Start at the first stream boundary of the pair of transmitters and
the result reader. At this cut their boundaries are simultaneous. -/
namespace Pinwheel.Collective.Carry

open Program.StreamingReady Pipeline Comparison

def tx : Cell := {lowDuration := 1, highDuration := 1, transmit := true, txEnableMode := true}

def rx : Cell := {lowDuration := 29, highDuration := 3, receive := true}

def sendCode : List Instruction :=
  [.driveWait held {mask := 1}, .stream tx none, .halt]

def receiveCode : List Instruction :=
  [.pulse {lowPins := held, highPins := held}, .stream rx none, .halt]

def source : Compiled sendCode held :=
  ⟨sendCode.map encode, by decide +kernel, rfl⟩

def reader : Compiled receiveCode {} :=
  ⟨receiveCode.map encode, by decide +kernel, rfl⟩

theorem words :
    source.words = [0x4000000400004, 0x80400000809, 2] ∧
    reader.words = [0x10400000, 0x8000018e9, 2] := by decide +kernel

abbrev Source (a : Nat) := Execution a source.program
abbrev Reader (a : Nat) := Execution a reader.program

variable {a n t : Nat}

def symbol (b : Bool) : List Pins := [drive b, drive b, drive b, drive b, {}]

@[simp] theorem symbol_length (b : Bool) : (symbol b).length = 5 := rfl

theorem tx_symbol : ∀ last b, Span.pins tx last b = symbol b := by decide +kernel

theorem rx_empty : ∀ last, Span.pins rx last false = List.replicate 35 {} := by decide +kernel

theorem send {s : Source a} (l : Ledger s) (xs prior : List Bool)
    (pre : Span.Next (s.state t) tx xs.length)
    (used : (l.record t).consumed = prior)
    (ready : l.Supplied t 5 prior xs) :
    Emits s (t+1) (xs.flatMap symbol) ∧
    (l.record (t+5*xs.length)).consumed = prior ++ xs ∧
    Span.Next (s.state (t+5*xs.length)) tx 0 := by
  induction xs generalizing t prior
  · exact ⟨trivial, by simpa using used, pre⟩
  rename_i b xs ih
  have cut : Span.Ready (s.state t) tx (xs.length+1) := by simpa [Span.Next] using pre
  have op := cut.2.2.1
  obtain ⟨can, bit, more⟩ := l.select (t := t) (b := b) (by rw [used]; exact ready.head)
    cut.1 (by rw [op]; rfl) (by rw [op]; rfl) (by rw [op]; rfl)
  obtain ⟨bits, next, _, count⟩ := Span.cell l cut can (bit := b) (by simpa [tx] using bit)
  rw [tx_symbol] at bits
  rw [more, used] at count
  obtain ⟨sent, done, last⟩ := ih _ next count ready.tail
  rw [List.flatMap_cons, List.length_cons, show t+5*(xs.length+1) = t+5+5*xs.length by omega]
  refine ⟨bits.append ?_, ?_, last⟩
  · rw [symbol_length, show t+1+5 = t+5+1 by omega]
    exact sent
  · simpa [List.append_assoc, show Span.size tx = 5 from rfl] using done

def samples (r : Reader a) (t : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => (r.input (t+28)).rawInputs[0] :: samples r (t+35) n

def Room (r : Reader a) (t n : Nat) : Prop :=
  ∀ i, i < n → (r.state (t+35*i)).rx.writable

theorem listen {r : Reader a} (l : Ledger r) (n : Nat)
    (pre : Span.Next (r.state t) rx n) (space : Room r t n) :
    Emits r (t+1) (List.replicate (35*n) {}) ∧
    (l.record (t+35*n)).captured = (l.record t).captured ++ samples r t n ∧
    Span.Next (r.state (t+35*n)) rx 0 := by
  induction n generalizing t
  · exact ⟨trivial, by simp [samples], pre⟩
  rename_i n ih
  have cut : Span.Ready (r.state t) rx (n+1) := by simpa [Span.Next] using pre
  have room : (r.state t).rx.writable := by simpa using space 0 (by omega)
  have can : (r.state t).canReserve := by
    simp [State.canReserve, State.txReady, State.rxReady, cut.2.2.1, Instruction.cell, rx, room]
  obtain ⟨drives, next, capture, _⟩ := Span.cell l cut can (bit := false) (by rfl)
  rw [rx_empty] at drives
  have tap : Span.receive rx (r.state (t+1+rx.lowDuration.val)) = [(r.input (t+28)).rawInputs[0]] := by
    change [(r.state (t+28+2)).samplerSecond[0]] = _
    rw [sampling]
  rw [tap] at capture
  rw [show Span.size rx = 35 from rfl] at next capture
  have rest : Room r (t+35) n := by
    intro i lt
    rw [show t+35+35*i = t+35*(i+1) by omega]
    exact space (i+1) (by omega)
  obtain ⟨idle, seen, last⟩ := ih next rest
  rw [show t+35*(n+1) = t+35+35*n by omega]
  refine ⟨?_, ?_, last⟩
  · rw [show 35*(n+1) = 35+35*n by omega, ← List.replicate_append_replicate]
    apply drives.append
    rw [List.length_replicate, show t+1+35 = t+35+1 by omega]
    exact idle
  · simp [seen, capture, samples]

end Pinwheel.Collective.Carry
