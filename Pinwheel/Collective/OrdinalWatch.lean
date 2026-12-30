import Pinwheel.Collective.OrdinalStamp

/-! Watch the returning bank of any two-phase computation without a return
path to it. One extra input can restrict the rows a listener counts. -/
namespace Pinwheel.Collective.Ordinal

open Classical Skew Strobe
open Alternate (Layer Path)
variable {A B : Type} {bus n q i j t : Nat}
variable {left : A → Chip bus} {right : B → Chip bus}
variable {u : Nat → A → Prop} {v : Nat → B → Prop}
variable {obs : Chip bus} {enable : Nat → Prop}
variable {pin : B → Fin 3} {lag : B → Lag} {channel : Line}

def detect (B : Type) (enable : Nat → Prop) : Layer Unit B :=
  ⟨fun j _ => enable j,fun _ _ => True⟩

def event (v : Nat → B → Prop) (enable : Nat → Prop) :=
  fun j => enable (j+1) ∧ ¬∃ b, v (j+1) b

structure Watch (obs : Chip bus) (right : B → Chip bus) (enable : Nat → Prop)
    (pin : B → Fin 3) (lag : B → Lag) (channel : Line) (t n q : Nat) : Prop where
  lead : ∃ f r, Launch veto obs.run f r ∧ f+12 = t ∧ r+1 = q
  wire : Harness (fun _ => obs) right (detect B enable) pin (fun _ => lag) (fun _ => channel)
    7 t (n+1) (t+12*n+13) n
  last : Alignment.Final obs.run (t+12)

theorem detect.eq : (detect B enable).fire (j+1) (v (j+1)) () = event v enable j := by
  simp [Alternate.Layer.fire,detect,Alternate.free,event]

theorem Watch.warm (w : Watch obs right enable pin lag channel t n q)
    (board : Executes left right u v t n) (hot : ∃ b, v 0 b) : Primed obs.run (t+12) q := by
  obtain ⟨f,r,go,eq,rfl⟩ := w.lead
  have first := w.wire.test (Nat.succ_pos n) (board.read 0 (Nat.zero_le _)) ()
  have no : ¬(detect B enable).fire 0 (v 0) () := by
    obtain ⟨b,on⟩ := hot
    exact fun yes => yes.2 ⟨b,trivial,on⟩
  have init := boot go (t := t) (by omega) (w.wire.pre () (by omega))
  exact init.later (by omega) (first.quiet no)

theorem Watch.read (w : Watch obs right enable pin lag channel t n q)
    (board : Executes left right u v t n) (hot : ∃ b, v 0 b) :
    Listener obs.run (t+12) n q (event v enable) := by
  refine ⟨w.warm board hot,?_,?_,?_,?_,w.last⟩
  · intro j lt
    have h := w.wire.test (by omega : j+1 < n+1) (board.read (j+1) lt) ()
    rw [detect.eq,show t+12*(j+1) = t+12+12*j by omega] at h
    exact h
  · rw [show t+12+12*n = t+12*(n+1) by omega,show t+12*(n+1)+1 = t+12*n+13 by omega]
    exact w.wire.extra ()
  · intro j le
    rw [show t+12+12*n+1 = t+12*n+13 by omega]
    exact w.wire.clear.core j le (board.clear j le).2 ()
  intro j lt
  rw [show t+12+12*n+1 = t+12*n+13 by omega]
  exact w.wire.clear.gap j lt ()

end Pinwheel.Collective.Ordinal
