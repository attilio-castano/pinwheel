import Pinwheel.Collective.ReceiveBound
import Pinwheel.Collective.Span
import Pinwheel.Collective.Duration

/-! Use the sample at the beginning of each three-clock duplex cell
to recover the previous bit. One trailing release drains the record.
All positions are preloaded. Count the space in the actual RX queue. -/
namespace Pinwheel.Collective.Echo

open Program.StreamingReady Pipeline Comparison

def cell : Cell := {transmit := true, receive := true, txEnableMode := true}
def code : List Instruction := [.stream cell none, .halt]
def program : Compiled code {} := ⟨code.map encode, by decide +kernel, rfl⟩

abbrev Node := Execution 1 program.program
def pin (bit : Bool) := sink (if bit then 0 else 1)

variable {q : Node} {l : Ledger q} {t n : Nat} {b : Bool} {xs : List Bool}

structure Entry (q : Node) (t : Nat) (bits : List Bool) : Prop where
  ready : Span.Ready (q.state t) cell bits.length 0
  loaded : Loaded (q.state t) bits
  room : Rate.held (q.state t) + bits.length ≤ 64

def raw (q : Node) (t : Nat) := (q.input t).rawInputs[0]

theorem words : program.words = [0x80c00000001, 2] := by
  decide +kernel

theorem sends : ∀ x y, Span.pins cell x y = [pin y, pin y, {}] := by
  decide +kernel

theorem Entry.reserve (s : Entry q t (b::xs)) : (q.state t).canReserve := by
  have room := s.room
  have write : (q.state t).rx.writable := by
    apply decide_eq_true
    change (q.state t).rx.count.val < 2
    unfold Rate.held at room
    simp only [List.length_cons] at room
    omega
  simp [State.canReserve, s.loaded.ready, State.rxReady, write]

theorem Entry.selected (s : Entry q t (b::xs)) :
    (q.state t).selectedTx.data[31] = b ∧ Loaded (q.state (t+1)) xs := by
  have can := s.reserve
  obtain ⟨ph, _, op, _⟩ := s.ready
  rw [ticking q (by simp [ph, Phase.busy])]
  obtain ⟨rest, step, read⟩ := s.loaded.flow program.program (q.input t)
  simp [State.txEvent, State.consumes, can, ph, op, Instruction.cell, Instruction.isStream,
    cell] at read
  exact ⟨read.1.symm, read.2.symm ▸ step⟩

theorem charge (l : Ledger q) (busy : (q.state t).phase.busy)
    (untimed : (q.state t).timedOut = false)
    (next : (q.state t).captures → (q.state t).remaining ≠ 1#16) :
    Rate.held (q.state (t+1)) ≤ Rate.held (q.state t) + (q.state t).captures.toNat := by
  rw [q.transition]
  apply Nat.le_trans (Nat.le_add_right _ (32 * (Rate.served (q.state t) (q.input t)).toNat))
  exact Nat.le_of_eq (Rate.balance _ _ _ (l.consistent t).1 ⟨busy, q.runtime _, untimed, next⟩)

theorem off (l : Ledger q) (ph : (q.state t).phase = .boundary ∨ (q.state t).phase = .high) :
    Rate.held (q.state (t+1)) ≤ Rate.held (q.state t) := by
  have quiet : (q.state t).captures = false := by
    rcases ph with eq | eq <;> simp [State.captures, eq]
  have cost := charge (t := t) l (by rcases ph with eq | eq <;> simp [eq, Phase.busy])
    (by rcases ph with eq | eq <;> simp [State.timedOut, eq]) (by simp [quiet])
  simpa [quiet] using cost

theorem Entry.body (s : Entry q t (b::xs)) :
    (q.state (t+1)).phase = .low ∧ (q.state (t+1)).remaining.toNat = xs.length+1 ∧
    (q.state (t+2)).phase = .high := by
  obtain ⟨ph, _, _, rem⟩ := s.ready
  have low : (q.state (t+1)).phase = .low ∧ (q.state (t+1)).countdown = 0 ∧
      (q.state (t+1)).remaining.toNat = xs.length+1 := by
    rw [ticking q (by simp [ph, Phase.busy])]
    simp [clock, engine, ph, s.reserve, s.ready.2.2.1, Instruction.cell, cell, rem]
  refine ⟨low.1, low.2.2, ?_⟩
  have current : (q.state (t+1)).current = .stream cell none := by
    rw [ticking q (by simp [ph, Phase.busy])]
    simp [clock, engine, ph, s.reserve, s.ready.2.2.1]
  rw [ticking q (t := t+1) (by simp [low.1, Phase.busy])]
  simp [clock, engine, low.1, low.2.1, current, Instruction.hasHighGuard, State.enterHigh]

theorem Entry.advance (s : Entry q t (b::xs)) : Loaded (q.state (t+3)) xs := by
  obtain ⟨low, _, high⟩ := s.body
  have step := s.selected.2.keep (h := q) (t := t+1) (by simp [low, Phase.busy]) (by simp [low])
  exact step.keep (h := q) (t := t+2) (by simp [high, Phase.busy]) (by simp [high])

theorem Entry.credit (s : Entry q t (b::xs)) (l : Ledger q) (pos : 0 < xs.length) :
    Rate.held (q.state (t+3)) + xs.length ≤ 64 := by
  obtain ⟨low, rem, high⟩ := s.body
  have a := off (t := t) l (.inl s.ready.1)
  have m := charge (t := t+1) l (by simp [low, Phase.busy]) (by simp [State.timedOut, low])
    (by simp [BitVec.toNat_eq, rem, Nat.ne_of_gt pos])
  have z := off (t := t+2) l (.inr high)
  have lim := s.room
  rw [List.length_cons] at lim
  change Rate.held (q.state (t+3)) ≤ _ at z
  change Rate.held (q.state (t+2)) ≤ _ at m
  cases e : (q.state (t+1)).captures <;> simp [e] at m <;> omega

theorem Entry.step (s : Entry q (t+1) (b::xs)) (l : Ledger q) :
    (q.state (t+2)).pins = pin b ∧ (q.state (t+3)).pins = pin b ∧
    Span.Next (q.state (t+4)) cell xs.length 0 ∧
    (l.record (t+4)).captured = (l.record (t+1)).captured ++ [raw q t] := by
  obtain ⟨out, last, take, _⟩ := Span.cell l (bit := b) s.ready s.reserve
    (by simpa only [cell, Bool.true_and] using s.selected.1)
  rw [sends] at out
  refine ⟨out.1, out.2.1, last, ?_⟩
  change (l.record (t+4)).captured = (l.record (t+1)).captured ++
    [(q.state (t+2)).samplerSecond[0]] at take
  rw [sampling] at take
  exact take

theorem Entry.tail (s : Entry q (t+1) (b::xs)) (l : Ledger q) (more : 0 < xs.length) :
    Entry q (t+4) xs := by
  refine ⟨?_, s.advance, s.credit l more⟩
  simpa only [Span.Next, if_neg (Nat.ne_of_gt more)] using (s.step l).2.2.1

theorem Entry.doneStep (s : Entry q (t+1) [true]) (l : Ledger q) :
    (q.state (t+5)).phase = .completed ∧
    (l.record (t+5)).captured = (l.record (t+1)).captured ++ [raw q t] := by
  obtain ⟨_, _, exit, take⟩ := s.step l
  have ready : (q.state (t+4)).phase = .fetch ∧ (q.state (t+4)).pc = 1 := exit
  have busy : (q.state (t+4)).phase.busy := by simp [ready.1, Phase.busy]
  rw [ticking q busy, l.inside busy]
  have row : program.program.fetch 1 = some .halt := by decide +kernel
  simp [clock, engine, ready.1, ready.2, row, State.stop, BitTrace.clock, State.rxEvent,
    State.captures, take]

end Pinwheel.Collective.Echo
