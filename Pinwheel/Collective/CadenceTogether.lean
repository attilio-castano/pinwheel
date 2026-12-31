import Pinwheel.Collective.CadencePad

/-! With exact taps all observers start the drain at the earliest sender's idle. -/
namespace Pinwheel.Collective.Cadence

open Program.StreamingReady Pipeline Cycle Feedback
open Feedback.Drain (Fell Idle)
open Histogram (marker Silent)
open Stages

variable {a f t i j k m n q δ : Nat} {p : Program} {h : Execution a p}
variable {d : Profile} {u v w : List Bool}
open Tally SampleLine
open Strobe (Chip)

variable {I : Type} {party : I → Chip a} {lags : I → Nat}
variable {locals : I → List Bool} {low high : Fin 256}

def hear (low high : Fin 256) : Profile := ⟨low,high,1,0⟩

def Earliest (lags : I → Nat) (δ : Nat) :=
  (∃ x, lags x = δ) ∧ ∀ x, δ ≤ lags x

theorem initial (bank : Ballot party locals lags f t w) :
    ∃ δ, δ ≤ 1 ∧ Earliest lags δ := by
  by_cases some : ∃ x, lags x = 0
  · exact ⟨0,by decide,some,fun _ => Nat.zero_le _⟩
  have one (x : I) : lags x = 1 := by
    have := bank.lag x
    have ne : lags x ≠ 0 := fun h => some ⟨x,h⟩
    omega
  obtain ⟨x⟩ := bank.participant
  exact ⟨1,Nat.le_refl _,⟨x,one x⟩,fun m => Nat.le_of_eq (one m).symm⟩

theorem delay (bank : Ballot party locals lags f t w) (first : Earliest lags δ)
    (wire : Line party h f) (pos : 0 < w.length)
    (lo : t+4*w.length ≤ i) (hi : i < t+4*w.length+δ) :
    (hear low high).matchAt h i = false := by
  have lead := bank.lead
  apply Bool.eq_false_iff.mpr
  intro hit
  change (guard high).matchAt h i = true at hit
  rw [matchLow,wire _ (by omega)] at hit
  obtain ⟨x,enabled⟩ := hit
  have := first.2 x
  have := bank.lag x
  have late : lags x = 1 := by omega
  have bound : w.length-1 < (locals x).length := by rw [bank.words.length]; omega
  rw [show i = t+lags x+4*(w.length-1)+3 by omega,aligned (bank.send x) bound (by decide),sink] at enabled
  simp at enabled

theorem exactTail (bank : Ballot party locals lags f t w) (first : Earliest lags δ)
    (wire : Line party h f) (lo : t+4*w.length+δ ≤ i) :
    (hear low high).matchAt h i := by
  have lead := bank.lead
  change (guard high).matchAt h i = true
  rw [matchLow,wire _ (by omega)]
  obtain ⟨x,hx⟩ := first.1
  refine ⟨x,?_⟩
  rw [(bank.send x).after (by rw [emitWidth,bank.words.length]; omega),sink]

theorem synchronizedTail (bank : Ballot party locals lags f t w) (first : Earliest lags δ)
    (wire : Line party h f) (cfg : Reader (hear low high) h f n q)
    (lead : f+(hear low high).gap ≤ t)
    (pos : 0 < k) (rate : (hear low high).stride = 4*k)
    (pad : Padded k w) (spare : hits k 0 w < n) :
    Edge h (t+2) (date (hear low high) t k n w δ + q) := by
  have signal : Meter.Envelope (hear low high) h t 4 1 w := bank.during (r := high) wire
  obtain ⟨v,trace,packed⟩ := signal.packed
  have nonempty : 0 < w.length := by
    obtain ⟨u,h⟩ := pad
    simp [h,off]
    omega
  have bill := (packed.lift pos 0 (Nat.zero_le _)).1
  apply measured cfg lead pos rate spare _ (pad.clear pos) trace packed.width
  · rw [rate]
    exact bill
  · rw [rate]
    obtain ⟨u,eq⟩ := pad
    rw [eq] at packed
    exact (suffix packed).clear (by omega)
  · exact fun _ => delay bank first wire nonempty
  · exact fun _ => exactTail bank first wire
  intro i lo hi
  exact bank.before (r := high) wire (by unfold Profile.gap at lo; omega) hi

theorem synchronizedOfSpare (bank : Ballot party locals lags f t w) (first : Earliest lags δ)
    (wire : Line party h f) (cfg : Meter.Start (hear low high) h f n)
    (lead : f+(hear low high).gap ≤ t)
    (pos : 0 < k) (rate : (hear low high).stride = 4*k)
    (pad : Padded k w) (spare : hits k 0 w < n) :
    Edge h (t+2) (date (hear low high) t k n w δ) := by
  exact synchronizedTail bank first wire (Reader.simple cfg) lead pos rate pad spare

theorem synchronized (bank : Ballot party locals lags f t w) (first : Earliest lags δ)
    (wire : Line party h f) (cfg : Meter.Start (hear low high) h f n)
    (lead : f+(hear low high).gap ≤ t)
    (pos : 0 < k) (rate : (hear low high).stride = 4*k)
    (pad : Padded k w) (duration : w.length ≤ k*n) :
    Edge h (t+2) (date (hear low high) t k n w δ) := by
  exact synchronizedOfSpare bank first wire cfg lead pos rate pad (pad.spare pos duration)

end Pinwheel.Collective.Cadence
