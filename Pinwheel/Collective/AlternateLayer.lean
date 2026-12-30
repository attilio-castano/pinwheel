import Pinwheel.Collective.AlternateClear

/-! A layer of two-input guards. A time-varying gate and
the wired NOR of a fixed set of predecessors determine each
pulse. Both input pins are specified at the sampling aperture. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i v q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}
variable {A B : Type} {left : A → Chip bus} {right : B → Chip bus}
variable {x : A → Nat} {y : B → Nat}

structure Layer (A B : Type) where
  gate : Nat → A → Prop
  edge : A → B → Prop

def free (L : Layer A B) (z : B → Prop) (i : A) :=
  ¬∃ u, L.edge i u ∧ z u

def Layer.fire (L : Layer A B) (j : Nat) (z : B → Prop) (i : A) :=
  L.gate j i ∧ free L z i

def flags (a : A → Chip bus) (t : Nat) :=
  fun i => ((a i).run.state t).pins.enabled[0] = true

def Show (a : A → Chip bus) (t : Nat) (z : A → Prop) :=
  ∀ i, Sends (a i).run t (z i)

structure Wire (a : A → Chip bus) (b : B → Chip bus) (L : Layer A B)
    (t n : Nat) : Prop where
  inputs : ∀ j, j < n → ∀ d, d < 2 → ∀ z, Show b (t+8*j) z →
    ∀ i, ((a i).run.input (t+8*j+d)).rawInputs =
    Feedback.PairClock.pack (decide (free L z i)) (decide (L.gate j i))
  gap : ∀ j, j < n → ∀ i, Silent (a i).run (t+8*j+2) (t+8*j+8)

variable {L : Layer A B} {R : Layer B A}
variable {z : B → Prop} {w : A → Prop}

def outputs (left : A → Chip bus) (pin : A → Fin 3) (t : Nat) :=
  fun a => ((left a).run.state t).pins.enabled[(pin a).val] = true

theorem Show.onPin (ready : Show left t w) (pin : A → Fin 3) {d : Nat} (lt : d < 2) :
    outputs left pin (t+d) = w := by
  funext a
  apply propext
  have see := ready a d lt
  unfold driven at see
  rw [outputs,see]
  have : ∀ p : Fin 3, veto.pulse.enabled[p.val]'p.isLt = true := by decide +kernel
  split <;> simp_all

theorem Show.eq (ready : Show left t w) {d : Nat} (lt : d < 2) :
    flags left (t+d) = w := by
  exact ready.onPin (fun _ => 0) lt

theorem Wire.read (wire : Wire left right L t n) (lt : j < n)
    (ready : Show right (t+8*j) z) (a : A) {d : Nat} (small : d < 2) :
    contact (left a).run (t+8*j+d) = true ↔ L.fire j z a := by
  rw [Strobe.packed (wire.inputs j lt d small z ready a)]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Layer.fire,and_comm]

theorem Wire.test (wire : Wire left right L t n) (lt : j < n)
    (ready : Show right (t+8*j) z) (a : A) :
    Test (left a).run (t+8*j) (L.fire j z a) := by
  exact ⟨wire.read lt ready a (d := 0) (by decide),
    fun no => Bool.eq_false_iff.mpr (mt (wire.read lt ready a (d := 1) (by decide)).mp no),
    wire.gap j lt a⟩

end Pinwheel.Collective.Alternate
