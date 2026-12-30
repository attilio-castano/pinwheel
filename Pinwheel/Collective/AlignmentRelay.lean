import Pinwheel.Collective.AlignmentCell

/-! A second guard takes a one-clock observation and restores the line shape.
The release interval has exactly the width needed for both possible test times. -/
namespace Pinwheel.Collective.Alignment

open Program.StreamingReady Pipeline Cycle Feedback
open Feedback.Drain (Fell)

variable {bus t n k j i f l : Nat} {p : Program} {h : Execution bus p}
variable {a b d e : Bool}

/-- Guarantee the next stage can use, with t measured at that stage. -/
def Wave (h : Execution bus p) (t : Nat) (d : Bool) :=
  ∀ i, t ≤ i → i < t+8 → pin h i = (!d && decide (i < t+6))

/-- At t the strobe is high and the other input equals NOT d. -/
structure Strobe (h : Execution bus p) (t : Nat) (d : Bool) : Prop where
  see : (unit true).matchAt h t = !d
  low : ∀ i, t < i → i < t+8 → (unit true).matchAt h i = false

structure Relayed (h : Execution bus p) (t n : Nat) (d : Bool) : Prop where
  next : (unit true).Live h (t+8) 0 (n+1+d.toNat)
  drive : Wave h (t+4) d

theorem Strobe.present (x : Strobe h t false) (last : p.fetch 1 = some .halt)
    (live : (unit true).Live h t 0 (n+2)) : Relayed h t n false := by
  have hit : Match h (unit true).guard t t := ⟨by omega, x.see, fun _ _ _ => by omega⟩
  refine ⟨live.next (by omega) hit, ?_⟩
  intro i lo hi
  have wave := live.pulse (by omega) hit last (i := i) (by omega) (by rw [unit.wake]; exact hi)
  rw [pin, wave, unit.wake, show (unit true).stride = 8 by rfl]
  simp only [lo, true_and, show t+8+2 = t+4+6 by omega]
  by_cases lt : i < t+4+6 <;> simp [lt,held]

theorem Strobe.absent (x : Strobe h t true) (last : p.fetch 1 = some .halt)
    (live : (unit true).Live h t 0 (n+2)) : Relayed h t n true := by
  have quiet : ∀ i, t ≤ i → i < t+8 → (unit true).matchAt h i = false := by
    intro i lo hi; rcases Nat.eq_or_lt_of_le lo with rfl|lt; exact x.see; exact x.low i lt hi
  have next := live.wait (by omega) (Nat.le_add_right t 8) quiet
  refine ⟨next, ?_⟩
  intro i lo hi
  by_cases after : t+8+2 ≤ i
  · rw [pin, next.mute (by omega) last after (by rw [unit.wake]; exact hi)]; rfl
  have before := live.wait (by omega) (t := i-2) (by omega) (fun j a b => quiet j a (by omega))
  rw [show i = i-2+2 by omega, exposed before]; rfl

theorem Strobe.relay (x : Strobe h t d) (last : p.fetch 1 = some .halt)
    (live : (unit true).Live h t 0 (n+2)) : Relayed h t n d := by
  cases d
  · exact x.present last live
  exact x.absent last live

def Wired (h : Execution bus p) (x y : Row) :=
  ∀ i, (h.input i).rawInputs = PairClock.pack (x i) (y i)

/-- Exactly the samples used by the horizontal worker. -/
structure Offer (x : Row) (e : Bool) (t l : Nat) (b : Bool) : Prop where
  body : ∀ i, t ≤ i → i < t+l → (x i == e) = !b
  edge : x (t+l) = e

structure Vertical (y : Row) (t : Nat) (d : Bool) : Prop where
  quiet : d = true → ∀ i, t ≤ i → i < t+8 → y i = false
  raised : d = false → ∀ i, t ≤ i → i < t+6 → y i

structure Clock (c : Row) (s : Nat) : Prop where
  now : c s
  later : ∀ i, s < i → i < s+8 → c i = false

variable {x y z : Row}

theorem Wave.vertical (w : Wave h t d) : Vertical (pin h) t d := by
  constructor
  · intro e i lo hi; rw [w i lo hi, e]; rfl
  intro e i lo hi; rw [w i lo (by omega), e, decide_eq_true hi]; rfl

theorem Wired.test (wire : Wired h x y) (e i) :
    (unit e).matchAt h i = ((x i == e) && y i) := by
  rw [Profile.matchAt, wire i]
  cases x i <;> cases y i <;> cases e <;> rfl

theorem Wired.inputs (wire : Wired h x y) (data : Offer x e t l b)
    (prior : Vertical y t d) (window : Range l) : Inputs e h t l b d := by
  have ⟨lo,hi⟩ := window
  constructor
  · intro eq i u v; rw [wire.test, prior.quiet eq i u v, Bool.and_false]
  · intro eq bit; rw [wire.test, data.body t (by omega) (by omega), prior.raised eq t (by omega) (by omega), bit]; rfl
  · intro eq bit i u v; rw [wire.test, data.body i u v, bit]; rfl
  intro eq; rw [wire.test, data.edge, prior.raised eq _ (by omega) (by omega), beq_self_eq_true]; rfl

theorem Wired.strobe (wire : Wired h x z) (pulse : Clock z t) (read : x t = !d) :
    Strobe h t d := by
  constructor
  · rw [wire.test, pulse.now, read]; simp
  intro i u v; rw [wire.test, pulse.later i u v, Bool.and_false]

end Pinwheel.Collective.Alignment
