import Pinwheel.Collective.AlignmentSkew

/-! One eight-tick alignment operation in an actual Ready execution. The
phase carries the horizontal bit. The guard needs only the two sampled wires. -/
namespace Pinwheel.Collective.Alignment

open Program.StreamingReady Pipeline Cycle Feedback
open Feedback.Drain (Fell)

variable {bus t n k j i f l : Nat} {p : Program} {h : Execution bus p}
variable {a b d e : Bool}

def unit (positive : Bool) : Profile := ⟨4, 0, 3, if positive then 3 else 2⟩

def offset (l : Nat) (a : Bool) := if a then 0 else l

def pin (h : Execution bus p) (t : Nat) := !(h.state t).pins.enabled[0]

def Range (l : Nat) := 4 ≤ l ∧ l ≤ 5

/-- Window of tested inputs. The raw condition may vary arbitrarily
after the late contact when d=0. When d=1 it must block the whole frame. -/
structure Inputs (e : Bool) (h : Execution bus p) (t l : Nat) (b d : Bool) : Prop where
  quiet : d = true → ∀ i, t ≤ i → i < t+8 → (unit e).matchAt h i = false
  early : d = false → b = false → (unit e).matchAt h t
  wait : d = false → b = true → ∀ i, t ≤ i → i < t+l → (unit e).matchAt h i = false
  late : d = false → (unit e).matchAt h (t+l)

theorem unit.wake (e t) : (unit e).wake t = t+4 := by
  change t+8+2-6 = t+4
  omega

theorem offset.le (a : Bool) (r : Range l) : offset l a ≤ 5 := by
  unfold offset Range at *
  split <;> omega

theorem exposed {q} (live : (unit e).Live h t q n) :
    pin h (t+2) = decide (1 ≤ q ∧ q ≤ 6) := by
  unfold pin
  rw [live.1.2.2.2.2.2]
  change (!((if decide (1 ≤ q ∧ q ≤ 6) then {} else held) : Pins).enabled[0]) = _
  cases (decide (1 ≤ q ∧ q ≤ 6)) <;> rfl

theorem Inputs.contact (x : Inputs e h t l b false) (a : Bool) :
    Match h (unit e).guard (t+offset l a) (t+offset l (right b false a)) := by
  cases a
  · exact ⟨Nat.le_refl _, x.late rfl, fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩
  cases b
  · exact ⟨Nat.le_refl _, x.early rfl rfl, fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩
  exact ⟨Nat.le_add_right _ _, x.late rfl, x.wait rfl rfl⟩

theorem Inputs.signal (x : Inputs e h t l b d) (window : Range l)
    (live : (unit e).Live h t (offset l a) (n+2)) : pin h (t+4) = !down b d a := by
  have ⟨lo,hi⟩ := window
  cases a
  · have seen := exposed (live.until (i := 2) (by omega) (show 2 ≤ l by omega))
    exact seen.trans (decide_eq_true (by change 1 ≤ l-2 ∧ l-2 ≤ 6; omega))
  change (unit e).Live h t 0 (n+2) at live
  cases d
  · cases b
    · exact exposed ((live.beginHigh (by omega) (x.early rfl rfl)).until (i := 1) (by omega) (show 1 ≤ 7 by decide))
    exact exposed (live.wait (by omega) (Nat.le_add_right t 2) (fun i a b => x.wait rfl rfl i a (by omega)))
  exact exposed (live.wait (by omega) (Nat.le_add_right t 2) (fun i a b => x.quiet rfl i a (by omega)))

theorem Inputs.carry (x : Inputs e h t l b d) (window : Range l)
    (live : (unit e).Live h t (offset l a) (n+2)) :
    (unit e).Live h (t+8) (offset l (right b d a)) (n+1+d.toNat) := by
  have r := offset.le a window
  have ready := live.until (by omega) (Nat.le_refl _)
  rw [Nat.sub_self] at ready
  cases d
  · have first := x.contact a
    have late := offset.le (right b false a) window
    have high := (ready.wait (by omega) first.1 first.2.2).beginHigh (by omega) first.2.1
    have endAt := high.until (i := 7-offset l (right b false a)) (by omega) (show _ ≤ 7 by omega)
    rw [show t+offset l (right b false a)+1+(7-offset l (right b false a)) = t+8 by omega,
      show (unit e).stride-1-(7-offset l (right b false a)) = offset l (right b false a) from
        show 7-(7-offset l (right b false a)) = _ by omega] at endAt
    exact endAt
  exact ready.wait (by omega) (by omega) (fun i lo hi => x.quiet rfl i (by omega) hi)

def cell (l : Nat) : Worker :=
  ⟨unit true, offset l, (fun b t => !b || decide (t = l)),
    (fun d t => !d && decide (t < 6)), true, 8⟩

theorem cell.valid (r : Range l) : Implements (cell l) ∧ Reads (cell l) 2 false := by
  have el : l = 4 ∨ l = 5 := by unfold Range at r; omega
  rcases el with rfl|rfl <;> refine ⟨⟨?_,?_,?_⟩,?_⟩
  all_goals first | (unfold Function.Injective; decide +kernel) | (unfold Reads; decide +kernel) | decide +kernel

end Pinwheel.Collective.Alignment
