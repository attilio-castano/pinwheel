import Pinwheel.Collective.AlternateNets

/-! The actual connections. A group line includes one
output of each option guard and one output of its echo.
The observed pin number can differ between copies. -/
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

def Early (bus t n : Nat) (c : Nat → Prop) :=
  ∃ (u v : Spare bus) (q : Chip bus) (p : Fin 3),
    c = phaseA u v q.run p ∧ u.runs .early t n ∧ v.runs .cut t n ∧ Clamp q.run (t+8*n+8) n

def Late (bus t n : Nat) (c : Nat → Prop) :=
  ∃ (u : Spare bus) (q : Chip bus) (p : Fin 3),
    c = phaseB u q.run p ∧ u.runs .late t n ∧ Clamp q.run (t+8*n+6) n

def maskA (c z : Nat → Prop) : Tap k m → Nat → Prop
  | (_,none) => z
  | (_,some _) => c

def dataA (c : Nat → Prop) (lanes : U → Fin k → Fin m → Source bus) : Tap k m → Nat → Prop
  | (_,none) => c
  | (b,some a) => signal lanes b a

def line (outer : Tap k m → Chip bus) (pin : Tap k m → Fin 3)
    (group : Fin k → Nat → Prop) (b : Fin k) (i : Nat) :=
  group b i ∧ ¬∃ a, outputs outer pin i (b,a)

def feedback (z : Nat → Prop) (inner : Fin k → Chip bus) (i : Nat) := z i ∧ read inner i

structure Wiring (outer : Tap k m → Chip bus) (inner : Fin k → Chip bus)
    (pin : Tap k m → Fin 3) (c z : Nat → Prop) (group : Fin k → Nat → Prop)
    (lanes : U → Fin k → Fin m → Source bus) (zero : Fin m) (t n : Nat) : Prop where
  front : Early bus t n c
  clock : Early bus t n z
  back : ∀ b, Late bus t n (group b)
  option : ∀ b a i, t ≤ i+6 → ((outer (b,some a)).run.input i).rawInputs =
    pack (decide (c i)) (decide (signal lanes b a i))
  echo : ∀ b i, t ≤ i+6 → ((outer (b,none)).run.input i).rawInputs =
    pack (decide (feedback z inner i)) (decide (c i))
  veto : ∀ b i, t ≤ i+6 → ((inner b).run.input i).rawInputs =
    pack (decide (line outer pin group b i)) (decide (signal lanes b zero i))
  stopA : ∀ a, Alignment.Final (outer a).run (t+8*n+11)
  stopB : ∀ b, Alignment.Final (inner b).run (t+8*n+9)

theorem Early.rhythm (go : Early bus t n c) : Rhythm c 8 (t+2) (n+1) 1 n := by
  obtain ⟨u,v,q,p,rfl,first,second,stop⟩ := go
  exact phaseA.rhythm first second stop p

theorem Late.rhythm (go : Late bus t n c) : Rhythm c 12 (t+6) n 3 n := by
  obtain ⟨u,q,p,rfl,last,stop⟩ := go
  exact phaseB.rhythm last stop p

end Pinwheel.Collective.Alternate
