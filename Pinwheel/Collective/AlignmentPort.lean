import Pinwheel.Collective.AlignmentSource

/-! Sufficient FIFO service and one trailing mismatch give all contacts
including the ones paid for by idle release. -/
namespace Pinwheel.Collective.Alignment

open Program.StreamingReady Pipeline Cycle Comparison

variable {bus t n k j i f : Nat} {p : Program} {h : Execution bus p}
variable {b : Bool} {ledger : Ledger h} {xs : List Bool} {x z u : Row}

/-- Denote the first test of a guard by f. Its transmitter must
reserve at f−3. No stall after this point. -/
structure Duplex (ledger : Ledger h) (xs : List Bool) (f : Nat) : Prop where
  bound : 3 ≤ f
  next : Span.Next (h.state (f-3)) source xs.length 0
  fresh : (ledger.record (f-3)).consumed = []
  supply : ledger.Supplied (f-3) 8 [] xs
  space : Span.Space h source (f-3) 8 xs.length
  last : Final h (f-3+8*xs.length)

structure Encodes (xs : List Bool) (n : Nat) (u : Row) : Prop where
  length : xs.length = n+1
  data : ∀ j, j < n → xs[j]? = some (!u j)
  tail : xs[n]? = some true

structure Provider (bus : Nat) where
  p : Program
  source : Execution bus p
  ledger : Ledger source
  offer : Row
  tx : List Bool

def Ready (s : Provider bus) (f n : Nat) :=
  Duplex s.ledger s.tx f ∧ Encodes s.tx n s.offer

def rx (s : Provider bus) (f : Nat) : Row :=
  fun j => !((s.ledger.record (f-3+8*(j+1)+8)).captured.getLast?).getD false

variable {s : Provider bus}

theorem Duplex.run (p : Duplex ledger xs f) : Span.Transfer ledger source (f-3) xs 0 [] := by
  exact Span.duplex ledger xs [] rfl p.next p.fresh p.supply p.space

theorem Duplex.symbol (p : Duplex ledger xs f) (bit : xs[j]? = some b) :
    Symbol (pin h) (strobe h) (f-3+8*j) b := by
  obtain ⟨fit,rfl⟩ := List.getElem?_eq_some_iff.mp bit
  exact source.emits p.run fit

theorem Ready.offer (good : Ready s f n) (lt : j < n) :
    Offer (pin s.source) true (f+8*j) 5 (s.offer j) := by
  have lo := good.1.bound
  have atPin := (good.1.symbol (good.2.data j lt)).shows
  rwa [Bool.not_not, show f-3+8*j+3 = f+8*j by omega] at atPin

theorem Ready.clock (good : Ready s f n) (lt : j < n) :
    Clock (strobe s.source) (f+8*j+4) := by
  have lo := good.1.bound; have size := good.2.length
  have next := source.emits good.1.run (i := j+1) (by omega)
  rw [show f-3+8*(j+1) = f-3+8*j+8 by omega] at next
  have clk := (good.1.symbol (good.2.data j lt)).pulse next
  rwa [show f-3+8*j+3+4 = f+8*j+4 by omega] at clk

theorem Ready.tail (good : Ready s f n) (j : Nat) (choice : i = 0 ∨ i = 5) :
    pin s.source (f+8*n+8*j+i) := by
  have lo := good.1.bound; have size := good.2.length
  by_cases zero : j = 0
  · have endAt := good.1.symbol good.2.tail
    rcases choice with rfl|rfl
    · exact endAt.body _ (by omega) (by omega)
    rw [show f+8*n+8*j+5 = f-3+8*n+8 by omega]; exact endAt.edge
  exact (source.rest good.1.run good.1.last (i := f+8*n+8*j+i) (by omega)).1

theorem Ready.sync (good : Ready s f n) (j : Nat) : strobe s.source (f+8*n+4+8*j) := by
  have lo := good.1.bound; have size := good.2.length
  by_cases zero : j = 0
  · rw [(good.1.symbol good.2.tail).clock _ (by omega) (by omega), decide_eq_true (by omega)]
  exact (source.rest good.1.run good.1.last (i := f+8*n+4+8*j) (by omega)).2

theorem Ready.read (good : Ready s f n) (lt : j < n) :
    rx s f j = !(s.source.input (f+8+8*j+1)).rawInputs[0] := by
  have lo := good.1.bound; have size := good.2.length
  rw [rx, source.read good.1.run (i := j+1) (by omega)]
  rw [show f-3+8*(j+1)+4 = f+8+8*j+1 by omega]

end Pinwheel.Collective.Alignment
