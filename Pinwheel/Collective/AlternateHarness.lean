import Pinwheel.Collective.AlternatePhases

/-! Connect a raw clock, a permission and the outputs of the
opposite bank. Translate these pointwise connections into
the guard assumptions, including the change of rate. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}
variable {A B : Type} {left : A → Chip bus} {right : B → Chip bus}
variable {x : A → Nat} {y : B → Nat}
variable {L : Layer A B} {R : Layer B A}
variable {u : Nat → A → Prop} {v : Nat → B → Prop}

open Feedback.PairClock (pack)

structure Harness (left : A → Chip bus) (right : B → Chip bus)
    (L : Layer A B) (pin : B → Fin 3) (mask data : A → Nat → Prop) (lead t slots gap n : Nat) : Prop where
  clock : ∀ a, Rhythm (mask a) lead t slots gap n
  read : ∀ a j, j < slots → ∀ d, d < 2 → (data a (t+8*j+d) ↔ L.gate j a)
  rest : ∀ a j, j ≤ n → data a (t+8*slots+gap+4*j)
  pins : ∀ a i, t ≤ i+lead → ((left a).run.input i).rawInputs =
    pack (decide (mask a i ∧ free L (outputs right pin i) a)) (decide (data a i))
  last : ∀ a, Alignment.Final (left a).run (t+8*slots+gap)

variable {pin : B → Fin 3} {mask data : A → Nat → Prop} {lead slots gap : Nat}

theorem Harness.shut (w : Harness left right L pin mask data lead t slots gap n)
    (a : A) (after : t ≤ i+lead) (quiet : ¬mask a i) : contact (left a).run i = false := by
  rw [packed (w.pins a i after)]
  simp [quiet]

theorem Harness.pre (w : Harness left right L pin mask data lead t slots gap n)
    (a : A) (after : t ≤ f+lead) : Silent (left a).run f t := by
  intro i lo hi
  exact w.shut a (by omega) ((w.clock a).start i (by omega) hi)

theorem Harness.wires (w : Harness left right L pin mask data lead t slots gap n) :
    Wire left right L t slots := by
  constructor
  · intro j lt d small z shown a
    have on := ((w.clock a).cell j lt d (by omega)).mpr small
    rw [w.pins a _ (by omega)]
    simp only [on,true_and,shown.onPin pin small,w.read a j lt d small]
  intro j lt a i lo hi
  apply w.shut a (by omega)
  have off := mt ((w.clock a).cell j lt (i-(t+8*j)) (by omega)).mp (by omega)
  rwa [show t+8*j+(i-(t+8*j)) = i by omega] at off

theorem Harness.extra (w : Harness left right L pin mask data lead t slots gap n)
    (a : A) : Silent (left a).run (t+8*slots) (t+8*slots+gap) := by
  intro i lo hi
  exact w.shut a (by omega) ((w.clock a).extra i lo hi)

theorem Harness.clear (w : Harness left right L pin mask data lead t slots gap n) :
    Clock left right (t+8*slots+gap) n := by
  refine ⟨?_,w.last⟩
  intro j le released a
  have openLine : free L (outputs right pin (t+8*slots+gap+4*j)) a := by
    rintro ⟨b,_,low⟩
    simp [outputs,released b] at low
  rw [w.pins a _ (by omega)]
  simp only [openLine,(w.clock a).clear j le,w.rest a j le,true_and,decide_true]
  rfl

end Pinwheel.Collective.Alternate
