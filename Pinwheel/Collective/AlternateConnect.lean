import Pinwheel.Collective.AlternateWiring

/-! Discharge the feedback guard contracts from the connections. -/
namespace Pinwheel.Collective.Alternate

open Classical Pooling Strobe
open Feedback.Drain (Fell)

variable {bus n k m j i t d : Nat} {U : Type}
variable {sheets : U → Sheet n k m} {lanes : U → Fin k → Fin m → Source bus}
variable {b : Fin k} {a zero : Fin m}
variable {outer : Tap k m → Chip bus} {inner : Fin k → Chip bus}
variable {pin : Tap k m → Fin 3} {seed : Fin k → Prop} {r : Nat}
variable {c z : Nat → Prop} {group : Fin k → Nat → Prop}

open Feedback.PairClock (pack)

theorem Wiring.up [Nonempty U] (go : Wiring outer inner pin c z group lanes zero t n)
    (offers : Codes sheets lanes zero t) :
    Harness outer inner (outward (fun _ _ => zero) (population sheets))
      (fun _ => 0) (maskA c z) (dataA c lanes) 8 (t+2) (n+1) 1 n := by
  constructor
  · rintro ⟨b,_|a⟩
    · exact go.clock.rhythm
    exact go.front.rhythm
  · rintro ⟨b,_|a⟩ j lt d small
    · exact iff_true_intro ((go.front.rhythm.cell j lt d (by omega)).mpr small)
    exact offers.early (by omega) small
  · rintro ⟨b,_|a⟩ j le
    · exact go.front.rhythm.clear j le
    exact offers.rest (by omega)
  · rintro ⟨b,_|a⟩ i after
    · rw [go.echo b i (by omega)]
      congr 1
      rw [decide_eq_decide]
      simp [feedback,read,maskA,free,outward,flags,outputs]
    rw [go.option b a i (by omega)]
    congr 1
    rw [decide_eq_decide]
    simp [maskA,free,outward]
  rw [show t+2+8*(n+1)+1 = t+8*n+11 by omega]
  exact go.stopA

theorem Wiring.down (go : Wiring outer inner pin c z group lanes zero t n)
    (offers : Codes sheets lanes zero t) :
    Harness inner outer (inward (fun _ _ => zero) (population sheets))
      pin group (fun b => signal lanes b zero) 12 (t+6) n 3 n := by
  constructor
  · exact fun b => (go.back b).rhythm
  · exact fun _ _ lt _ small => offers.late lt small
  · exact fun _ _ _ => offers.rest (by omega)
  · intro b i lo
    rw [go.veto b i (by omega)]
    congr 1
    rw [decide_eq_decide]
    simp [line,free,inward]
  rw [show t+6+8*n+3 = t+8*n+9 by omega]
  exact go.stopB

theorem Wiring.report [Nonempty U] (go : Wiring outer inner pin c z group lanes zero t n)
    (offers : Codes sheets lanes zero t)
    (begin : Launch outer inner (t+2) n seed) (hot : ∃ b, seed b)
    (best : Options.First (Options.mergeAll (population sheets)) r) :
    (∀ j, j ≤ n → ∀ d, d < 2 → (feedback z inner (t+2+8*j+d) ↔ r < j)) ∧
    (∀ b, Fell (outer (b,none)).run (t+8*n+15+4*r)) := by
  obtain ⟨run,tail⟩ := begin.run (go.up offers) (go.down offers)
  obtain ⟨see,doneAt⟩ := select hot best run tail
  rw [show t+8*n+15 = t+2+8*n+13 by omega]
  refine ⟨?_,doneAt⟩
  intro j le d lt
  rw [feedback,and_iff_right ((go.clock.rhythm.cell j (by omega) d (by omega)).mpr lt)]
  exact see j le d lt

end Pinwheel.Collective.Alternate
