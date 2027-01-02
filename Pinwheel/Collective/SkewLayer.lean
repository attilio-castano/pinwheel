import Pinwheel.Collective.SkewTogether

/-! The same mathematical layer as the aligned machine.
Only the timing contract changes. -/
namespace Pinwheel.Collective.Skew

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i d q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}
variable {A B : Type} {left : A → Chip bus} {right : B → Chip bus}
variable {x : A → Nat} {y : B → Nat}
open Alternate (Layer balance spent after Path)
variable {L : Layer A B} {R : Layer B A}
variable {z : B → Prop} {w : A → Prop}
variable {u : Nat → A → Prop} {v : Nat → B → Prop}

def Show (left : A → Chip bus) (t : Nat) (w : A → Prop) :=
  ∀ a, Shows (left a).run t (w a)

def Loaded (left : A → Chip bus) (u : Nat → A → Prop) (t n j : Nat) :=
  ∀ a, Primed (left a).run (t+12*j) (balance u n j a+1)

structure Frame (left : A → Chip bus) (u : Nat → A → Prop) (t n j : Nat) : Prop where
  next : Loaded left u t n (j+1)
  pulse : Show left (t+12*j+6) (u j)

def Wire (left : A → Chip bus) (right : B → Chip bus) (L : Layer A B) (t r : Nat) :=
  ∀ j, j < r → ∀ z, Show right (t+12*j) z → ∀ a, Test (left a).run (t+12*j) (L.fire j z a)

theorem Wire.frame (wires : Wire left right L t r) (lt : j < r)
    (live : Loaded left u t n j) (signal : Show right (t+12*j) z)
    (defn : u j = L.fire j z) (fit : ∀ a, spent u (j+1) a ≤ n) : Frame left u t n j := by
  have seen (a : A) : Test (left a).run (t+12*j) (u j a) := by
    rw [defn]; exact wires j lt z signal a
  have step (a : A) := by
    have armed := (live a).wait
    rw [balance.step (fit a)] at armed
    exact (seen a).step armed
  refine ⟨?_,fun a => (step a).2⟩
  intro a
  rw [Nat.mul_succ,←Nat.add_assoc]
  refine ⟨t+12*j+10,rfl,(step a).1,?_⟩
  exact fun i lo hi => (seen a).gap i (by omega) hi

end Pinwheel.Collective.Skew
