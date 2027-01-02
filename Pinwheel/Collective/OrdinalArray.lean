import Pinwheel.Collective.OrdinalLayers
import Pinwheel.Collective.SkewAssignment

/-! Offer array with no echo lines. The independent delay hypotheses
on the masks, offers and grant pulses are unchanged. -/
namespace Pinwheel.Collective.Ordinal

open Classical Skew Strobe Pooling
open Alternate (Layer Path outward inward population Source)
variable {bus n k i j t q : Nat} {U : Type}
variable {p : Sheet n k 2 → Prop} {seed : Fin k → Prop} {enable : Nat → Prop}
open Feedback.PairClock (pack)
variable {outer : Port k → Chip bus} {inner : Fin k → Chip bus}
variable {sheets : U → Sheet n k 2} {lanes : U → Fin k → Fin 2 → Source bus}
variable {mode : Fin k → Duty}

structure Layout (U : Type) (k : Nat) where
  clock : Port k → Line
  group : Fin k → Line
  pin : Port k → Fin 3
  down : Fin k → Port k → Lag
  out : Port k → U → Lag
  back : Fin k → U → Lag

def Layout.outside (l : Layout U k) (lanes : U → Fin k → Fin 2 → Source bus) (a : Port k) :=
  both (l.clock a) (net lanes (l.out a) a.1 a.2)

def Layout.inside (l : Layout U k) (lanes : U → Fin k → Fin 2 → Source bus) (b : Fin k) :=
  both (l.group b) (net lanes (l.back b) b 0)

def Layout.accept (l : Layout U k) (outer : Port k → Chip bus) (b : Fin k) (i : Nat) :=
  l.group b i ∧ ¬∃ a, taps outer l.pin l.down b i (b,a)

structure ArrayRun (outer : Port k → Chip bus) (inner : Fin k → Chip bus)
    (lanes : U → Fin k → Fin 2 → Source bus) (l : Layout U k) (t n : Nat) : Prop where
  front : ∀ a, Early bus t n (l.clock a)
  back : ∀ b, Late bus t n (l.group b)
  left : ∀ a i, t ≤ i+2 → ((outer a).run.input i).rawInputs =
    pack (decide (l.clock a i)) (decide (net lanes (l.out a) a.1 a.2 i))
  right : ∀ b i, t ≤ i+2 → ((inner b).run.input i).rawInputs =
    pack (decide (l.accept outer b i)) (decide (net lanes (l.back b) b 0 i))
  stopA : ∀ a, Alignment.Final (outer a).run (t+12*n+18)
  stopB : ∀ b, Alignment.Final (inner b).run (t+12*n+18)

variable {l : Layout U k}

/-- An unused input to the generic harness. No outer edge can see it. -/
def ignored : Lag := ⟨id,fun _ => Nat.le_refl _,fun _ => Nat.le_succ _⟩

theorem ArrayRun.up [Nonempty U] (board : ArrayRun outer inner lanes l t n)
    (go : Codes sheets lanes mode t) :
    Harness outer inner (can (population sheets)) (fun _ => 0) (fun _ _ => ignored)
      (l.outside lanes) 7 (t+5) (n+1) (t+5+12*n+13) n := by
  rw [show t+5+12*n+13 = t+12*n+18 by omega]
  refine ⟨by omega,fun a => go.out (board.front a),?_,board.stopA⟩
  intro a i lo
  rw [packed (board.left a i (by omega))]
  simp [Layout.outside,both,Alternate.free,can]

theorem ArrayRun.down (board : ArrayRun outer inner lanes l t n)
    (go : Codes sheets lanes mode t) :
    Harness inner outer (reject (population sheets)) l.pin l.down
      (l.inside lanes) 13 (t+5+6) n (t+5+12*n+13) n := by
  rw [show t+5+12*n+13 = t+12*n+18 by omega]
  refine ⟨by omega,fun b => go.back (board.back b),?_,board.stopB⟩
  intro b i lo
  rw [packed (board.right b i (by omega))]
  simp [Layout.accept,Layout.inside,both,Alternate.free,reject,and_comm,and_assoc]

theorem ArrayRun.run [Nonempty U] (board : ArrayRun outer inner lanes l t n)
    (go : Codes sheets lanes mode t) (start : Start outer inner (t+5) n seed) :
    Executes outer inner (signals (population sheets)) (conflicts (population sheets) seed)
      (t+5) n := by
  obtain ⟨machine,tail⟩ := start.run (board.up go) (board.down go)
  exact machine.go (path _ _) tail

end Pinwheel.Collective.Ordinal
