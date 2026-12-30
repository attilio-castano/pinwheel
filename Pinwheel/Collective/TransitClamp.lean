import Pinwheel.Collective.TransitLabel

/-! The release after the blank would leave empty state buses silent.
A timed unguarded cell pulls three buses down until all have drained. -/
namespace Pinwheel.Collective.Transit

open Program.StreamingReady Pipeline
open Feedback.Drain (Fell)
open Remoteness (Bits)
open Alignment (Provider Duplex pin strobe)
open Feedback.PairClock (pack)
open Strobe

variable {V E : Type} {bus t f i j n k m : Nat}
open Comparison

def sink : Pins := {enabled := 7}
def hold : Cell := {lowDuration := 5, lowPins := sink, highPins := sink}

def slots (n : Nat) := (4+7*n+7)/8
def clear (t n : Nat) := t+8*n+2

variable {p : Program} {h : Execution bus p}

structure Clamp (h : Execution bus p) (t n : Nat) : Prop where
  audit : Nonempty (Ledger h)
  start : ∃ f, f+6 = clear t n ∧ (h.input f).command = 3 ∧
    (h.state f).canStart (h.input f) ∧ (h.input f).startCount.toNat = slots n ∧
    ∀ i, i ≤ f → (h.state i).pins = {}
  word : p.fetch 0 = some (.stream hold none)
  last : Alignment.Final h (clear t n)

theorem mask : encode (.stream hold none) = 0x71c00029#64 := by
  decide +kernel

theorem slots.fit (n : Nat) : 0 < slots n ∧ 4+7*n ≤ 8*slots n ∧ 8*slots n < 4+7*n+8 := by
  unfold slots; omega

theorem Clamp.cell (l : Ledger h) (go : Span.Ready (h.state t) hold (k+1) 0) :
    (∀ i, t < i → i ≤ t+8 → (h.state i).pins = sink) ∧ Span.Next (h.state (t+8)) hold k 0 := by
  have ready : (h.state t).canReserve := by
    simp [State.canReserve, State.rxReady, State.txReady, go.2.2.1, Instruction.cell, hold]
  obtain ⟨pins,next,_⟩ := Span.cell l go ready (bit := false) rfl
  refine ⟨?_,next⟩
  intro i lo hi; let v : Fin 8 := ⟨i-(t+1),by omega⟩
  have eq : ∀ b, ∀ j : Fin 8, (Span.pins hold b false)[j.val]'j.isLt = sink := by decide +kernel
  rw [show i = t+1+v.val by unfold v; simp; omega]
  exact (pins.get _ v.isLt).trans (eq _ v)

theorem Clamp.train (l : Ledger h) (go : Span.Next (h.state t) hold k 0) :
    (∀ i, t < i → i ≤ t+8*k → (h.state i).pins = sink) ∧ Fetch (h.state (t+8*k)) 1 := by
  induction k generalizing t
  · exact ⟨fun _ _ _ => by omega, go⟩
  rename_i k ih; obtain ⟨out,next⟩ := cell l (show Span.Ready (h.state t) hold (k+1) 0 from go)
  obtain ⟨tail,fetch⟩ := ih next
  rw [show t+8*(k+1) = t+8+8*k by omega]
  refine ⟨?_,fetch⟩
  intro i lo hi; by_cases small : i ≤ t+8
  · exact out i lo small
  exact tail i (by omega) hi

theorem Clamp.wave (run : Clamp h t n) :
    (∀ i, i+4 < clear t n → (h.state i).pins = {}) ∧
    (∀ i, clear t n ≤ i+4 → i+4 ≤ clear t n+8*slots n → (h.state i).pins = sink) ∧
    Fell h (clear t n-4+8*slots n) := by
  obtain ⟨f,align,cmd,ok,count,quiet⟩ := run.start
  have start : h.state (f+1) = (h.state f).start p (h.input f) := by
    rw [h.transition]; simp [Program.StreamingReady.step,(h.runtime f).1,cmd,ok]
  have size := slots.fit n
  have go : Span.Ready (h.state (f+2)) hold (slots n) 0 ∧ (h.state (f+2)).pins = sink := by
    have nz : (h.input f).startCount ≠ 0#16 := by intro z; simp [z] at count; omega
    rw [ticking h (t := f+1) (by rw [start]; rfl), start]
    simp [Span.Ready,clock,engine,State.start,run.word,nz,count,hold,Program.Streaming.Cell.basePins]
  have first : Span.Next (h.state (f+2)) hold (slots n) 0 := by
    rw [Span.Next,if_neg (by omega)]; exact go.1
  obtain ⟨l⟩ := run.audit
  obtain ⟨out,fetch⟩ := train l first
  refine ⟨?_,?_,?_⟩
  · intro i lt; by_cases before : i ≤ f
    · exact quiet _ before
    rw [show i = f+1 by omega,start,State.start]; exact run.last.openPin
  · intro i lo hi; rcases Nat.eq_or_lt_of_le (by omega : f+2 ≤ i) with rfl|gt
    · exact go.2
    exact out i gt (by omega)
  rw [show clear t n-4 = f+2 by omega]
  exact ⟨by simp [fetch.1,Phase.busy],(halts (h := h) (t := f+2+8*slots n) fetch run.last.last).2⟩

structure Tap (bus : Nat) where
  chip : Chip bus
  out : Fin 3

def Tap.low (c : Tap bus) (t : Nat) := (c.chip.run.state t).pins.enabled[c.out.val]

variable {c : Tap bus}

theorem Clamp.release (cl : Clamp c.chip.run t n) (lt : i+4 < clear t n) :
    c.low i = false := by
  have off : ∀ u : Fin 3, ({} : Pins).enabled[u.val]'u.isLt = false := by decide +kernel
  rw [Tap.low, cl.wave.1 _ lt, off]

theorem Clamp.pull (cl : Clamp c.chip.run t n) (lo : clear t n ≤ i+4)
    (hi : i ≤ clear t n+7*n) : c.low i := by
  have on : ∀ u : Fin 3, sink.enabled[u.val]'u.isLt = true := by decide +kernel
  have fit := slots.fit n
  rw [Tap.low, cl.wave.2.1 _ lo (by omega), on]

end Pinwheel.Collective.Transit
