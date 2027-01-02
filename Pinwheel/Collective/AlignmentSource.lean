import Pinwheel.Collective.AlignmentArray
import Pinwheel.Collective.Span

/-! Each alignment transmitter both drives the common clock and samples a reply. -/
namespace Pinwheel.Collective.Alignment

open Program.StreamingReady Pipeline Cycle Comparison

variable {bus t n k j i f : Nat} {p : Program} {h : Execution bus p}
variable {b : Bool} {ledger : Ledger h} {xs : List Bool} {x z u : Row}

def source : Cell :=
  {lowDuration := 5, highDuration := 0, lowPins := {enabled := 2},
   transmit := true, receive := true, txEnableMode := true}

def strobe (h : Execution bus p) (t : Nat) := !(h.state t).pins.enabled[1]

/-- t is the reservation clock, one before the first pre-edge data. -/
structure Symbol (x z : Row) (t : Nat) (b : Bool) : Prop where
  body : ∀ i, t < i → i < t+8 → x i = b
  edge : x (t+8)
  clock : ∀ i, t < i → i ≤ t+8 → z i = decide (i = t+7)

theorem words :
    encode (.stream source none) = 0x80c00800029#64 ∧
    encode (unit true).instruction = 0x403c000010000021#64 ∧
    encode (unit false).instruction = 0x402c000010000021#64 ∧ encode .halt = 2#64 := by
  decide +kernel

theorem emitted (last : Bool) (out : Emits h (t+1) (Span.pins source last b)) :
    Symbol (pin h) (strobe h) t b := by
  have formula (j : Fin 8) : let pins := (Span.pins source last b)[j.val]'(by exact j.isLt)
      (!(pins.enabled[0])) = (b || decide (j.val = 7)) ∧
      (!(pins.enabled[1])) = decide (j.val = 6) := by
    revert j; cases last <;> cases b <;> decide +kernel
  have point (i) (lo : t < i) (hi : i ≤ t+8) :
      pin h i = (b || decide (i = t+8)) ∧ strobe h i = decide (i = t+7) := by
    let j : Fin 8 := ⟨i-(t+1), by omega⟩
    have atPin := out.get j.val j.isLt
    rw [show t+1+j.val = i by unfold j; simp; omega] at atPin
    rw [pin, strobe, atPin]
    have endAt : (i = t+8) = (j.val = 7) := by unfold j; simp; omega
    have see : (i = t+7) = (j.val = 6) := by unfold j; simp; omega
    simp only [endAt, see]; exact formula j
  constructor
  · intro i lo hi; rw [(point i lo (by omega)).1, decide_eq_false (by omega), Bool.or_false]
  · rw [(point _ (by omega) (by omega)).1]; simp
  exact fun i lo hi => (point i lo hi).2

theorem Symbol.shows (d : Symbol x z t b) : Offer x true (t+3) 5 (!b) := by
  constructor
  · intro i lo hi; rw [d.body i (by omega) (by omega)]; simp
  exact d.edge

theorem Symbol.pulse {a} (d : Symbol x z t b) (next : Symbol x z (t+8) a) :
    Clock z (t+3+4) := by
  constructor
  · rw [d.clock _ (by omega) (by omega), decide_eq_true (by omega)]
  intro i lo hi
  by_cases old : i ≤ t+8
  · rw [d.clock _ (by omega) old, decide_eq_false (by omega)]
  rw [next.clock _ (by omega) (by omega), decide_eq_false (by omega)]

theorem source.emits (run : Span.Transfer ledger source t xs 0 [])
    (fit : i < xs.length) : Symbol (pin h) (strobe h) (t+8*i) xs[i] := by
  exact emitted _ (run.output i fit)

theorem source.rest (run : Span.Transfer ledger source t xs 0 [])
    (endAt : Final h (t+8*xs.length)) (after : t+8*xs.length < i) :
    pin h i ∧ strobe h i := by
  have cut : Fetch (h.state (t+8*xs.length)) 1 := run.next
  obtain ⟨pins, phase⟩ := halts (h := h) (t := t+8*xs.length) cut endAt.last
  have atRest := idleAfter (h := h) (t := t+8*xs.length+1) (Or.inl phase) pins
    (fun j lo _ => endAt.quiet j (by omega)) after
  rw [pin, strobe, atRest.1, endAt.openPin]; exact ⟨rfl,rfl⟩

theorem source.capture (run : Span.Transfer ledger source t xs 0 []) (fit : i < xs.length) :
    (ledger.record (t+8*i+8)).captured =
      (ledger.record (t+8*i)).captured ++ [(h.input (t+8*i+4)).rawInputs[0]] := by
  have out := run.input i fit
  change (ledger.record (t+8*i+8)).captured =
    (ledger.record (t+8*i)).captured ++ [(h.state (t+8*i+4+2)).samplerSecond[0]] at out
  rwa [sampling] at out

theorem source.read (run : Span.Transfer ledger source t xs 0 []) (fit : i < xs.length) :
    ((ledger.record (t+8*i+8)).captured.getLast?).getD false =
      (h.input (t+8*i+4)).rawInputs[0] := by
  rw [source.capture run fit]; simp

end Pinwheel.Collective.Alignment
