import Pinwheel.Collective.StrobeBoard

/-! Duplex transmitter with its clock shorted to its data in enable mode.
A zero deletes one strobe. An independent driver can also veto that strobe. -/
namespace Pinwheel.Collective.Strobe

open Program.StreamingReady Pipeline
open Feedback.Drain (Fell)
open Remoteness (Bits)
open Alignment (Provider Duplex pin strobe)
open Feedback.PairClock (pack)

/-- t is the first strobe on the pin. -/
structure Sends (s : Provider bus) (t n : Nat) (bits : Bits Nat) : Prop where
  start : ∃ f, Duplex s.ledger s.tx f ∧ t = f+4
  length : s.tx.length = n
  data : ∀ j, j < n → s.tx[j]? = some (bits j)

def shorted (s : Provider bus) : Bits Nat := fun i => pin s.source i && strobe s.source i

structure Marks (z : Bits Nat) (t n : Nat) (bits : Bits Nat) : Prop where
  point : ∀ j, j < n → z (t+8*j) = bits j
  edge : ∀ j, j < n → ∀ i, t+8*j ≤ i+6 → i ≤ t+8*j+1 → i ≠ t+8*j → z i = false

variable {V : Type} {bus t f i j n k m : Nat}
variable {s : Provider bus} {bits : Bits Nat} {x y : Bits Nat}

theorem Sends.presents (send : Sends s t n bits) (lt : j < n) :
    ∀ d, d ≤ 6 → pin s.source (t+8*j-d) = bits j := by
  intro d le; obtain ⟨f,tx,rfl⟩ := send.start
  have lo := tx.bound; exact (tx.symbol (send.data j lt)).body _ (by omega) (by omega)

theorem Sends.clock (send : Sends s t n bits) :
    Marks (strobe s.source) t n (fun _ => true) := by
  obtain ⟨f,tx,eq⟩ := send.start; have lo := tx.bound
  constructor
  · intro j lt; rw [(tx.symbol (send.data j lt)).clock _ (by omega) (by omega), decide_eq_true (by omega)]
  intro j lt i a b ne; rw [(tx.symbol (send.data j lt)).clock _ (by omega) (by omega), decide_eq_false (by omega)]

theorem Marks.mask (sync : Marks y t n bits) (z : Bits Nat) :
    Marks (fun i => z i && y i) t n (fun j => z (t+8*j) && bits j) := by
  constructor
  · intro j lt; rw [sync.point j lt]
  intro j lt i a b ne; rw [sync.edge j lt i a b ne, Bool.and_false]

theorem Sends.shorted (send : Sends s t n bits) : Marks (shorted s) t n bits := by
  constructor
  · intro j lt; rw [Strobe.shorted, send.clock.point j lt, Bool.and_true]; exact send.presents lt 0 (by decide)
  exact (send.clock.mask (pin s.source)).edge

theorem Marks.leading (events : Marks y t n bits) (pos : 0 < n)
    (lo : t ≤ i+6) (hi : i < t) : y i = false := by
  exact events.edge 0 pos _ (by omega) (by omega) (by omega)

theorem Marks.gap (events : Marks y t n bits) (lt : j+1 < n)
    (lo : t+8*j < i) (hi : i < t+8*(j+1)) : y i = false := by
  by_cases early : i ≤ t+8*j+1
  · exact events.edge j (by omega) _ (by omega) early (by omega)
  exact events.edge (j+1) lt _ (by omega) (by omega) (by omega)

def received (s : Provider bus) (t j : Nat) :=
  ((s.ledger.record (t+8*(j+1)+1)).captured.getLast?).getD false

/-- The clock line may be inhibited locally, but it cannot clock
a chip between strobes. -/
def Gated {p : Program} (h : Execution bus p) (y : Bits Nat) (sense := true) :=
  ∀ i, y i = false → contact h i sense = false

variable {p : Program} {h : Execution bus p}

theorem Sends.reply (send : Sends s t n bits) (lt : j+1 < n) :
    received s t j = (s.source.input (t+8*j+5)).rawInputs[0] := by
  obtain ⟨f,tx,eq⟩ := send.start; have lo := tx.bound; have len := send.length
  have result := Alignment.source.read tx.run (i := j+1) (by omega)
  rw [show f-3+8*(j+1)+8 = t+8*(j+1)+1 by omega, show f-3+8*(j+1)+4 = t+8*j+5 by omega] at result
  exact result

theorem packed {a b} (line : (h.input i).rawInputs = pack a b) :
    contact h i = (a && b) := by
  rw [contact, line]; cases a <;> cases b <;> decide +kernel

theorem Gated.start {sense} (quiet : Gated h y sense) (train : Marks y t n bits) (pos : 0 < n)
    {b} (align : f+lead b = t) : Silent h (f+5) t sense := by
  intro i lo hi; apply quiet; apply train.leading pos _ hi
  unfold lead at align; split at align <;> omega

theorem Gated.gap {sense} (quiet : Gated h y sense) (train : Marks y t n bits) (lt : j+1 < n) :
    Silent h (t+8*j+1) (t+8*(j+1)) sense := by
  intro i lo hi; exact quiet i (train.gap lt lo hi)

end Pinwheel.Collective.Strobe
