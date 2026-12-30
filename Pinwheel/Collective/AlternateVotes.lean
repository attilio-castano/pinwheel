import Pinwheel.Collective.AlternateTimestamp

/-! On each non-paired line the slow transmitter can
record the joint approval. The shortest low reads the
previous row. Its last useful bit arrives at the blank. -/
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
variable {x : U} {mode : Duty} {row : Fin n}

def Duty.shift : Duty → Nat
  | .early => 1
  | .cut | .late => 0

def Duty.delay : Duty → Nat
  | .early => 7
  | .cut => 1
  | .late => 3

def pick (s : Source bus) (mode : Duty) (q j : Nat) := returned s q (j+mode.shift)

theorem Duty.aligned (mode : Duty) :
    mode.atRaw (t+8*(j+mode.shift)) = t+8*j+mode.delay := by
  cases mode <;> simp [atRaw,cell,shift,delay] <;> omega

theorem Takes.read {net : Nat → Prop}
    (rx : Takes s net t n q) (run : Served s mode.cell t (n+1)) (lt : j < n) :
    pick s mode q j ↔ net (t+8*j+mode.delay) := by
  have le : j+mode.shift ≤ n := by cases mode <;> simp [Duty.shift] <;> omega
  rw [pick,rx.sample run le,Duty.aligned]

theorem Codes.slow (offers : Codes sheets lanes zero t) (other : a ≠ zero) (u : U) :
    ∃ m, Single (lanes u b a) (sheets u) b a m t := by
  simpa [Coded,other] using offers u b a

theorem Codes.held (offers : Codes sheets lanes zero t) (other : a ≠ zero) (mode : Duty) :
    signal lanes b a (t+8*row.val+mode.delay) ↔
      allow (Options.mergeAll (population sheets)) row b a := by
  rw [Options.mergeAll.allow,owners,signal]
  apply forall_congr'
  intro u
  obtain ⟨m,tx⟩ := offers.slow (b := b) other u
  have lo : 0 < mode.delay := by cases mode <;> decide
  have hi : mode.delay < 8 := by cases mode <;> decide
  rw [tx.data (Nat.le_of_lt row.isLt) lo hi]
  simp [okAt,row.isLt]

theorem Codes.votes (offers : Codes sheets lanes zero t) (other : a ≠ zero)
    (run : Served s mode.cell t (n+1)) (rx : Takes s (signal lanes b a) t n q) :
    pick s mode q row.val ↔ allow (Options.mergeAll (population sheets)) row b a := by
  exact (rx.read run row.isLt).trans (offers.held other mode)

end Pinwheel.Collective.Alternate
