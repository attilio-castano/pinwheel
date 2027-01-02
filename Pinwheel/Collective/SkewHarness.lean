import Pinwheel.Collective.SkewDelay

/-! Separate programmed opportunities from feedback.
The two pin tests can share their inputs with other guards. -/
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
variable {pin : B → Fin 3} {lag : A → B → Lag} {a : A}
variable {grant : A → Line} {first last slots lead : Nat}

structure Schedule (x : Line) (gate : Nat → Prop) (lead t slots last n : Nat) : Prop where
  start : ∀ i, t ≤ i+lead → i < t → ¬x i
  cell : ∀ j, j < slots → Aperture x (t+12*j) (gate j)
  gap : ∀ j, j < slots → quiet x (t+12*j+3) (t+12*j+12)
  extra : quiet x (t+12*slots) last
  clear : ∀ j, j ≤ n → x (last+10*j+1)
  shut : ∀ j, j < n → quiet x (last+10*j+7) (last+10*j+10)

structure Harness (left : A → Chip bus) (right : B → Chip bus) (L : Layer A B)
    (pin : B → Fin 3) (lag : A → B → Lag) (grant : A → Line)
    (lead t slots last n : Nat) : Prop where
  earlier : t ≤ last
  time : ∀ a, Schedule (grant a) (fun j => L.gate j a) lead t slots last n
  inputs : ∀ a i, t ≤ i+lead → (contact (left a).run i ↔
    grant a i ∧ Alternate.free L (taps right pin lag a i) a)
  final : ∀ a, Alignment.Final (left a).run last

theorem Harness.low (w : Harness left right L pin lag grant lead t slots last n) (a : A)
    (after : t ≤ i+lead) (off : ¬grant a i) :
    contact (left a).run i = false := by
  exact Bool.eq_false_iff.mpr (fun on => off ((w.inputs a i after).mp on).1)

theorem Harness.pre (w : Harness left right L pin lag grant lead t slots last n) (a : A)
    (after : t ≤ f+lead) : Silent (left a).run f t := by
  exact fun i lo hi => w.low a (by omega) ((w.time a).start i (by omega) hi)

theorem Harness.test (w : Harness left right L pin lag grant lead t slots last n) (lt : j < slots)
    (seen : Show right (t+12*j) z) (a : A) :
    Test (left a).run (t+12*j) (L.fire j z a) := by
  have pulse := (w.time a).cell j lt
  constructor
  · rintro ⟨on,free⟩
    rw [w.inputs a _ (by omega),seen.eq (by omega) (by omega)]
    exact ⟨pulse.core on,free⟩
  · intro no i lo hi
    apply Bool.eq_false_iff.mpr
    rw [Ne,w.inputs a _ (by omega),seen.eq lo hi]
    rintro ⟨yes,free⟩
    exact pulse.block (fun on => no ⟨on,free⟩) i lo hi yes
  exact fun i lo hi => w.low a (by omega) ((w.time a).gap j lt i lo hi)

theorem Harness.wire (w : Harness left right L pin lag grant lead t slots last n) : Wire left right L t slots := by
  exact fun _ lt _ seen a => w.test lt seen a

theorem Harness.extra (w : Harness left right L pin lag grant lead t slots last n) (a : A) :
    Silent (left a).run (t+12*slots) last := by
  exact fun i lo hi => w.low a (by omega) ((w.time a).extra i lo hi)

theorem Harness.clear (w : Harness left right L pin lag grant lead t slots last n) : Clock left right last n := by
  have up := w.earlier
  refine ⟨?_,?_,w.final⟩
  · intro j le free a
    rw [w.inputs a _ (by omega)]
    exact ⟨(w.time a).clear j le,free.open⟩
  intro j lt a i lo hi
  exact w.low a (by omega) ((w.time a).shut j lt i lo hi)

end Pinwheel.Collective.Skew
