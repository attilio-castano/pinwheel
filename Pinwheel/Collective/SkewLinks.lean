import Pinwheel.Collective.SkewCompose

/-! One delay function per driver as seen by each receiver.
The feedback and the masks are resolved on the same pin. -/
namespace Pinwheel.Collective.Skew

open Classical Strobe Pooling
open Alternate (Tap Layer outward inward population Served Source released okAt askAt)
variable {bus n k t i j r d : Nat} {U : Type}
variable {sheets : U → Sheet n k 2} {lanes : U → Fin k → Fin 2 → Source bus}
variable {mode : Fin k → Duty} {lag : U → Lag}
variable {b : Fin k} {a : Fin 2} {u : U}
variable {outer : Tap k 2 → Chip bus} {inner : Fin k → Chip bus}
variable {seed : Fin k → Prop}

open Feedback.PairClock (pack)

structure Links (U : Type) (k : Nat) where
  clock : Tap k 2 → Line
  copy : Fin k → Line
  group : Fin k → Line
  pa : Tap k 2 → Fin 3
  pb : Fin k → Fin 3
  up : Tap k 2 → Fin k → Lag
  down : Fin k → Tap k 2 → Lag
  out : Tap k 2 → U → Lag
  back : Fin k → U → Lag

def Links.data (l : Links U k) (lanes : U → Fin k → Fin 2 → Source bus) :
    Tap k 2 → Line
  | (b,none) => l.copy b
  | (b,some a) => net lanes (l.out (b,some a)) b a

def Links.outside (l : Links U k) (lanes : U → Fin k → Fin 2 → Source bus) (a : Tap k 2) :=
  both (l.clock a) (l.data lanes a)

def Links.inside (l : Links U k) (lanes : U → Fin k → Fin 2 → Source bus) (b : Fin k) :=
  both (l.group b) (net lanes (l.back b) b 0)

def Links.A (l : Links U k) (inner : Fin k → Chip bus) (a : Tap k 2) (i : Nat) :=
  l.clock a i ∧ ¬∃ b, a.2 = none ∧ taps inner l.pb l.up a i b

def Links.B (l : Links U k) (outer : Tap k 2 → Chip bus) (b : Fin k) (i : Nat) :=
  l.group b i ∧ ¬∃ a, taps outer l.pa l.down b i (b,a)

structure Wiring (outer : Tap k 2 → Chip bus) (inner : Fin k → Chip bus)
    (lanes : U → Fin k → Fin 2 → Source bus) (l : Links U k) (t n : Nat) : Prop where
  front : ∀ a, Early bus t n (l.clock a)
  copy : ∀ b, Early bus t n (l.copy b)
  back : ∀ b, Late bus t n (l.group b)
  left : ∀ a i, t ≤ i+2 → ((outer a).run.input i).rawInputs =
    pack (decide (l.A inner a i)) (decide (l.data lanes a i))
  right : ∀ b i, t ≤ i+2 → ((inner b).run.input i).rawInputs =
    pack (decide (l.B outer b i)) (decide (net lanes (l.back b) b 0 i))
  stopA : ∀ a, Alignment.Final (outer a).run (t+12*n+18)
  stopB : ∀ b, Alignment.Final (inner b).run (t+12*n+18)

variable {l : Links U k}

theorem Wiring.assembly [Nonempty U] (w : Wiring outer inner lanes l t n)
    (go : Codes sheets lanes mode t) :
    Assembly outer inner (fun _ _ => 0) (population sheets) l.pa l.pb l.up l.down
      (l.outside lanes) (l.inside lanes) (t+5) := by
  have eq : t+5+12*n+13 = t+12*n+18 := by omega
  constructor
  · rw [eq]
    refine ⟨by omega,?_,?_,w.stopA⟩
    · rintro ⟨b,_|a⟩
      · exact (w.front (b,none)).both (w.copy b)
      exact go.out (w.front (b,some a))
    intro a i lo
    rw [packed (w.left a i (by omega))]
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact and_right_comm
  rw [eq]
  refine ⟨by omega,fun b => go.back (w.back b),?_,w.stopB⟩
  intro b i lo
  rw [packed (w.right b i (by omega))]
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  simp [Links.B,Links.inside,both,Alternate.free,inward,and_comm,and_assoc,and_left_comm]

end Pinwheel.Collective.Skew
