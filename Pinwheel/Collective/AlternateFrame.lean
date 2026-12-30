import Pinwheel.Collective.AlternateLayer

/-! A successful data or blank sample consumes one credit.
Compute each vertex's balance from the abstract pulse sequence. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i v q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}
variable {A B : Type} {left : A → Chip bus} {right : B → Chip bus}
variable {x : A → Nat} {y : B → Nat}
variable {L : Layer A B} {R : Layer B A}
variable {z : B → Prop} {w : A → Prop}

variable {u : Nat → A → Prop} {v' : Nat → B → Prop}

noncomputable def spent (u : Nat → A → Prop) (j : Nat) (i : A) :=
  Options.hits (fun t => u t i) j

noncomputable def balance (u : Nat → A → Prop) (n j : Nat) (i : A) := n - spent u j i

def Loaded (a : A → Chip bus) (u : Nat → A → Prop) (t n j : Nat) :=
  ∀ i, Armed (a i).run (t+8*j) (balance u n j i+1)

structure Frame (a : A → Chip bus) (u : Nat → A → Prop) (t n j : Nat) : Prop where
  next : Loaded a u t n (j+1)
  pulse : Show a (t+8*j+4) (u j)
  free : Clear a (t+8*j+7)

theorem spent.add (u : Nat → A → Prop) (j : Nat) (i : A) :
    spent u (j+1) i = spent u j i + Pooling.bit (u j i) := by
  rw [spent,Options.hits]
  rfl

theorem spent.bound (u : Nat → A → Prop) (j : Nat) (i : A) : spent u j i ≤ j := by
  induction j
  · exact Nat.le_refl _
  rename_i j ih
  rw [add,Pooling.bit]
  split <;> omega

theorem balance.step {a : A} (fit : spent u (j+1) a ≤ n) :
    balance u n j a+1 = balance u n (j+1) a+1+Pooling.bit (u j a) := by
  unfold balance
  rw [spent.add] at fit ⊢
  omega

theorem Wire.frame (wires : Wire left right L t r) (lt : j < r)
    (live : Loaded left u t n j) (signal : Show right (t+8*j) z)
    (defn : u j = L.fire j z) (fit : ∀ a, spent u (j+1) a ≤ n) : Frame left u t n j := by
  have step (a : A) := by
    have seen : Test (left a).run (t+8*j) (u j a) := by rw [defn]; exact wires.test lt signal a
    have go := live a
    rw [balance.step (fit a)] at go
    exact seen.step go
  refine ⟨?_,fun a => (step a).2.1,fun a => (step a).2.2⟩
  intro a
  rw [Nat.mul_succ,←Nat.add_assoc]
  exact (step a).1

end Pinwheel.Collective.Alternate
