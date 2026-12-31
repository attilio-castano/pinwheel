import Pinwheel.Collective.SampleLinePulse

/-! A bank of independent streams resolves to the same signal at every chosen observer. -/
namespace Pinwheel.Collective.SampleLine

open Tally Program.StreamingReady Pipeline
open Strobe (Chip)
open Cycle (hits act Profile)
open Feedback.Drain (Fell)

variable {a f t n i j k m δ : Nat} {p : Program} {h : Execution a p}
variable {u w : List Bool} {I : Type} {party : I → Chip a} {lags : I → Nat}
variable {locals : I → List Bool} {r : Fin 256}

structure Ballot (party : I → Chip a) (locals : I → List Bool) (lags : I → Nat)
    (f t : Nat) (w : List Bool) : Prop where
  participant : Nonempty I
  lead : f+3 ≤ t
  lag : ∀ m, lags m ≤ 1
  words : Overlay w locals
  send : ∀ m, Send (party m).run f (t+lags m) (locals m)

variable (q : Ballot party locals lags f t w) (link : Line party h f)

include q link in
theorem Ballot.before (lo : f+2 ≤ i) (hi : i < t) : (guard r).matchAt h i = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  rw [matchLow,link i lo] at bad
  obtain ⟨m,yes⟩ := bad
  rw [(q.send m).before lo (by omega),sink] at yes
  contradiction

include q link in
theorem Ballot.bit (hj : j < w.length) (hi : i < 4) :
    (guard r).matchAt h (t+4*j+i) = true ↔
    ∃ m, (locals m)[j]'(by rw [q.words.length]; exact hj) = true ∧ pulse (lags m) i = true := by
  have := q.lead
  rw [matchLow,link _ (by omega)]
  have lt (m : I) : j < (locals m).length := by rw [q.words.length]; exact hj
  simp only [fun m => delayed (q.send m) q.lead (q.lag m) (lt m) hi,sink,Bool.and_eq_true]

include q link in
theorem Ballot.during : Meter.Envelope (guard r) h t 4 1 w := by
  refine ⟨by decide,?_⟩
  intro j hj
  rw [q.words.get hj]
  constructor
  · rintro ⟨m,act⟩
    rw [q.bit link hj (by decide)]
    exact ⟨m,act,by have := q.lag m; simp [pulse]; omega⟩
  intro blank i hi
  apply Bool.eq_false_iff.mpr
  intro hit
  rw [q.bit link hj hi] at hit
  obtain ⟨m,active,_⟩ := hit
  have now := (q.words.get hj).mpr ⟨m,active⟩
  simp [now] at blank

include q link in
theorem Ballot.after (lo : t+4*w.length+1 ≤ i) : (guard r).matchAt h i := by
  have := q.lead
  rw [matchLow,link _ (by omega)]
  obtain ⟨m⟩ := q.participant
  refine ⟨m,?_⟩
  have := q.lag m
  rw [(q.send m).after (by rw [emitWidth,q.words.length]; omega),sink]

include q link in
theorem Ballot.fall (cfg : Meter.Start (guard r) h f n) (rate : (guard r).stride = 4*k)
    (pos : 0 < k) (reserve : hits k 0 w < n) :
    ∃ δ, δ ≤ 1 ∧ Fell h (Meter.date t 4 k n w+δ) := by
  have := q.lead
  exact cfg.reported (by omega) rfl rate pos reserve (fun _ => q.before link) (q.during link)
    (fun _ => q.after link)

include q link in
theorem Ballot.read (cfg : Meter.Start (guard r) h f n) (rate : (guard r).stride = 4*k)
    (pos : 0 < k) (reserve : hits k 0 w < n) :
    ∃ c, Fell h c ∧ c < t+4*w.length+4*k*(n+1) ∧
      Meter.report t 4 k n w.length c = (hits k 0 w,act k w 0) := by
  have := q.lead
  rw [← rate]
  exact cfg.readable (by omega) rfl rate pos reserve (fun _ => q.before link) (q.during link)
    (fun _ => q.after link)

end Pinwheel.Collective.SampleLine
