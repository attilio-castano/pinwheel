import Pinwheel.Collective.AlternateSamples

/-! Every receiver wired to z at the late duty can recover the first index. -/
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

variable {s : Source bus} {q : Nat}

structure Takes (s : Source bus) (net : Nat → Prop) (t n q : Nat) : Prop where
  closed : Closed s (t+8*(n+1)) q
  wired : ∀ i, t ≤ i+1 → ((s.chip.run.input i).rawInputs[0] = true ↔ net i)

def index (bits : List Bool) := bits.count false - 1

theorem Takes.sample {net : Nat → Prop} {mode : Duty}
    (rx : Takes s net t n q) (run : Served s mode.cell t (n+1)) (le : j ≤ n) :
    returned s q j ↔ net (mode.atRaw (t+8*j)) := by
  rw [run.returned rx.closed (Nat.lt_succ_of_le le),sensed]
  exact rx.wired _ (by unfold Duty.atRaw; omega)

theorem Takes.length {net : Nat → Prop} {mode : Duty}
    (rx : Takes s net t n q) (run : Served s mode.cell t (n+1)) :
    (exportAt s q).length = n+1 := by
  have cap := run.exported (by rw [Duty.size]; exact rx.closed)
  rw [Duty.size,run.scan (Nat.le_refl _)] at cap
  rw [cap,List.length_ofFn]

theorem unary {xs : List Bool} (len : xs.length = n+1) (le : r ≤ n)
    (bits : ∀ j, j ≤ n → (xs[j]?.getD false = true ↔ r < j)) :
    xs = List.replicate (r+1) false ++ List.replicate (n-r) true := by
  apply List.ext_getElem
  · simp [len]
    omega
  intro i fit _
  have bit := bits i (by omega)
  rw [List.getElem?_eq_getElem fit,Option.getD_some] at bit
  rw [Bool.eq_iff_iff,bit]
  by_cases left : i < r+1
  · rw [List.getElem_append_left (by simp [left])]
    simp
    omega
  rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt left)]
  simp
  omega

theorem Wiring.result [Nonempty U] (go : Wiring outer inner pin c z group lanes zero t n)
    (offers : Codes sheets lanes zero t)
    (begin : Launch outer inner (t+2) n seed) (hot : ∃ b, seed b)
    (best : Options.First (Options.mergeAll (population sheets)) r)
    (run : Served s (Duty.cell .late) t (n+1)) (rx : Takes s (feedback z inner) t n q) :
    exportAt s q = List.replicate (r+1) false ++ List.replicate (n-r) true := by
  apply unary (rx.length run) best.le
  intro j le
  have bit := rx.sample run le
  rw [show Duty.atRaw .late (t+8*j) = t+2+8*j+1 by
    change t+8*j+4-1 = _; omega] at bit
  exact bit.trans ((go.report offers begin hot best).1 j le 1 (by decide))

theorem Wiring.index [Nonempty U] (go : Wiring outer inner pin c z group lanes zero t n)
    (offers : Codes sheets lanes zero t)
    (begin : Launch outer inner (t+2) n seed) (hot : ∃ b, seed b)
    (best : Options.First (Options.mergeAll (population sheets)) r)
    (run : Served s (Duty.cell .late) t (n+1)) (rx : Takes s (feedback z inner) t n q) :
    Alternate.index (exportAt s q) = r := by
  simp [Alternate.index,go.result offers begin hot best run rx,List.count_replicate]

end Pinwheel.Collective.Alternate
