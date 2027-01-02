import Pinwheel.Collective.SpectrumPool

/-! Read a distributed sum of ceilings from a real terminal marker, using an exact credit requirement. -/
namespace Pinwheel.Collective.Spectrum

open Cycle Stages Cadence

variable {g d k K W n i m t j : Nat} {gs us : List Nat} {I : Type}
  {r : I → Nat} {vs : I → List Nat}
open SampleLine Program.StreamingReady Pipeline
open Strobe (Chip)

variable {a f δ : Nat} {p : Program} {h : Execution a p}
  {party : I → Chip a} {lags : I → Nat} {locals : I → List Bool}
  {low high : Fin 256}

def stop (t W d n : Nat) (gs : List Nat) (δ : Nat) (low : Fin 256) :=
  t+4*(W*gs.length)+4*(d*(n-bill d gs))+δ-low.val

theorem Peak.ballot (h : Peak gs vs) (width : Wide W d gs) (participant : Nonempty I)
    (lead : f+3 ≤ t) (lag : ∀ x, lags x ≤ 1)
    (send : ∀ x, Tally.Send (party x).run f (t+lags x) (encode W (vs x))) :
    Ballot party (fun x => encode W (vs x)) lags f t (encode W gs) := by
  exact ⟨participant,lead,lag,h.pooled width,send⟩

theorem alarmTail {q : Nat} (bank : Ballot party locals lags f t (encode W gs)) (first : Earliest lags δ)
    (wire : Tally.Line party h f) (cfg : Reader (hear low high) h f n q)
    (lead : f+(hear low high).gap ≤ t)
    (pos : 0 < d) (rate : (hear low high).stride = 4*d)
    (wide : Wide W d gs) (ne : gs ≠ []) (spare : bill d gs < n) :
    Edge h (t+2) (stop t W d n gs δ low + q) := by
  have pad := suffix wide ne
  have eq := read pos wide
  have raw := synchronizedTail bank first wire cfg lead pos rate pad (by omega)
  have bal := balance pos (encode W gs)
  rw [width wide,pad.clear pos,eq] at bal
  have le := Nat.mul_le_mul_left d (Nat.le_of_lt spare)
  rw [stop,Nat.mul_sub]
  rw [date] at raw
  change Edge h (t+2) (t+4*(d*n)+4*served d 0 (encode W gs)+δ-low.val + q) at raw
  rwa [show t+4*(W*gs.length)+4*(d*n-d*bill d gs)+δ-low.val =
      t+4*(d*n)+4*served d 0 (encode W gs)+δ-low.val by omega]

theorem alarm (bank : Ballot party locals lags f t (encode W gs)) (first : Earliest lags δ)
    (wire : Tally.Line party h f) (cfg : Meter.Start (hear low high) h f n)
    (lead : f+(hear low high).gap ≤ t)
    (pos : 0 < d) (rate : (hear low high).stride = 4*d)
    (wide : Wide W d gs) (ne : gs ≠ []) (spare : bill d gs < n) :
    Edge h (t+2) (stop t W d n gs δ low) := by
  exact alarmTail bank first wire (Reader.simple cfg) lead pos rate wide ne spare

end Pinwheel.Collective.Spectrum
