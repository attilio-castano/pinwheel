import Pinwheel.Collective.HistogramScan
import Pinwheel.Collective.Span

/-! The ordinary stream used on each side of the overlap calendar.
Prove the release interval from one accepted TX bit and its two sink pins. -/
namespace Pinwheel.Collective.Histogram

open Program.StreamingReady Pipeline
open Feedback.PairClock (pack)

variable {a t f i u c e q l r : Nat} {p d z : Program}
  {h : Execution a p} {k : Execution a d} {s : Execution a z}
variable {n : Nat} {σ : Skew} {x : Slot} {xs : List Slot} {v : BitVec 2} {u₁ u₂ : List Bool}
variable {right last bit : Bool} {δ j : Nat} {bs : List Bool}

def splitAt (n : Nat) (right : Bool) : Nat :=
  if right then 4*n-2 else 4*n+2

def park (right : Bool) : Pins := if right then holdB else {enabled := 1}

def offer (n : Nat) (right : Bool) : Cell :=
  { lowDuration := Fin.ofNat _ (splitAt n right - 1)
    highDuration := Fin.ofNat _ (period n - splitAt n right - 2)
    lowPins := park right
    highPins := if right then {} else holdB
    transmit := true
    txEnableMode := true }

def aperture (n : Nat) (right : Bool) (δ i : Nat) : Prop :=
  (if right then splitAt n right else 0) + δ ≤ i ∧
  i < (if right then period n - 1 else splitAt n right) + δ

def clear (v : Pins) := !v.enabled[0] && !v.enabled[1]

def Output (v : Pins) (yes : Prop) : Prop :=
  v.levels = 0 ∧ v.enabled[2] = false ∧ (clear v = true ↔ yes)

def Scale (n : Nat) := 2 ≤ n ∧ n ≤ 63

theorem Scale.durations (size : Scale n) (right : Bool) :
    (offer n right).lowDuration.val+1 = splitAt n right ∧
    (offer n right).highDuration.val+1 = period n - 1 - splitAt n right ∧
    0 < splitAt n right ∧ splitAt n right < period n - 1 := by
  obtain ⟨lo,hi⟩ := size
  cases right <;> simp [offer,Fin.ofNat,period,splitAt] <;> omega

theorem Scale.size (size : Scale n) (right : Bool) :
    Span.size (offer n right) = period n := by
  obtain ⟨a,b,_,c⟩ := size.durations right
  unfold Span.size
  omega

theorem parkClosed (right : Bool) : Output (park right) False := by
  cases right <;> simp [Output,clear,park,holdB]

theorem base (n : Nat) (right last : Bool) :
    (offer n right).basePins false last = park right := by
  cases right <;> cases last <;> simp [offer,park,holdB,Program.Streaming.Cell.basePins]

theorem data (n : Nat) (right high last bit : Bool) :
    Output ((offer n right).dataPins high last bit) (bit ∧ high = right) := by
  cases right <;> cases high <;> cases last <;> cases bit <;>
    simp [Output,clear,offer,park,holdB,Program.Streaming.Cell.dataPins,Program.Streaming.Cell.basePins]

theorem Scale.drive (size : Scale n)
    (out : Comparison.Emits h t (Span.pins (offer n right) last bit))
    (lt : i < period n) :
    (h.state (t+i)).pins = if i < splitAt n right then
      (offer n right).dataPins false last bit
    else if i < period n - 1 then (offer n right).dataPins true last bit else park right := by
  obtain ⟨low,high,_,within⟩ := size.durations right
  have endAt : splitAt n right + (period n - 1 - splitAt n right) = period n - 1 := by omega
  have pos : i < (Span.pins (offer n right) last bit).length := by
    simp only [Span.pins,List.length_append,List.length_replicate,low,high,endAt,
      List.length_cons,List.length_nil]
    omega
  rw [out.get i pos]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem pos]
  simp only [Span.pins,List.getElem?_append,List.getElem?_replicate,List.length_append,
    List.length_replicate,low,high,endAt,base]
  repeat' first | rfl | omega | split | simp [show i - (period n - 1) = 0 by omega]

theorem Scale.closed (size : Scale n)
    (out : Comparison.Emits h t (Span.pins (offer n right) last bit)) :
    (h.state (t + (period n - 1))).pins = park right := by
  obtain ⟨_,_,_,within⟩ := size.durations right
  rw [size.drive out (by omega),if_neg (by omega),if_neg (by omega)]

theorem Scale.window (size : Scale n)
    (out : Comparison.Emits h (t+δ) (Span.pins (offer n right) last bit))
    (before : δ = 1 → (h.state t).pins = park right) (lag : δ ≤ 1) (lt : i < period n) :
    Output (h.state (t+i)).pins (bit ∧ aperture n right δ i) := by
  obtain ⟨_,_,_,within⟩ := size.durations right
  by_cases started : δ ≤ i
  · rw [show t+i = t+δ+(i-δ) by omega,size.drive out (by omega)]
    split
    · rename_i lo
      have eq : aperture n right δ i ↔ false = right := by
        cases right <;> simp [aperture] <;> omega
      rw [eq]
      exact data _ _ _ _ _
    split
    · rename_i hi
      have eq : aperture n right δ i ↔ true = right := by
        cases right <;> simp [aperture] <;> omega
      rw [eq]
      exact data _ _ _ _ _
    have no : ¬ aperture n right δ i := by cases right <;> simp [aperture] <;> omega
    simpa [no] using parkClosed right
  have no : ¬ aperture n right δ i := by cases right <;> simp [aperture] <;> omega
  rw [show t+i = t by omega,before (by omega)]
  simpa [no] using parkClosed right

end Pinwheel.Collective.Histogram
