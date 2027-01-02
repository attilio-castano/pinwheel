import Pinwheel.Collective.SingleBusIntervals
import Pinwheel.Collective.SingleBusProgram

/-! Bounds for two bounded waits followed by just one private stream
(count 0/1) on the table side. Independent unit-coefficient path delays.
A restriction on this addressing plan, even granting a free waveform. -/
namespace Pinwheel.Collective.SingleBus

namespace Intervals
open Flow.Quiet.CellRun
open Program.StreamingReady

def Fits (arm : Nat) (event : Nat) := arm ≤ event ∧ event ≤ arm + 254

/-- Per input, abstract everything before the final two waits
into two arbitrary arrival times. Remove constant path offsets.
The table may have one extra count-controlled stream. -/
structure Pair (n : Nat) where
  arms : Nat × Nat
  bias : Nat
  stamp : Fin (2^n) → Nat
  start : Fin (2^n) → Nat
  extra : Row
  count : Fin (2^n) → Nat
  pos : Fin (2^n) → Nat
  ready : ∀ x, Fits arms.1 (stamp x) ∧ Fits arms.2 (start x) ∧ count x ≤ 1
  diff : ∀ x, pos x + start x + extra.period * count x = bias + stamp x

def Pair.all (p : Pair n) (signs : List Bool) (d : Nat) :=
  ∀ f, Covers p.pos signs d f

variable {n d : Nat} {p : Pair n} {signs : List Bool}

theorem Pair.width (p : Pair n) : ∃ o, ∀ x, o ≤ p.pos x ∧ p.pos x ≤ o + 1021 := by
  refine ⟨p.bias + p.arms.1 - (p.arms.2+767),?_⟩
  intro x
  obtain ⟨⟨a,c⟩,⟨l,h⟩,bit⟩ := p.ready x
  have eq := p.diff x
  have bound : p.extra.period ≤ 513 := by unfold Row.period; omega
  have added := Nat.mul_le_mul bound bit
  omega

theorem Pair.capacity (ok : p.all signs d) (paths : n ≤ signs.length) :
    (2^n-1)*(n*d+1) ≤ 1021 := by
  obtain ⟨o,lim⟩ := p.width
  have u : Universal p.pos (signs.length*d) := fun f => timing.mp (ok f)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right d paths) 1))
    (span u lim)

theorem Pair.ceiling (ok : p.all signs d) (paths : n ≤ signs.length)
    (six : 6 ≤ n) (two : 2 ≤ d) : n = 6 ∧ d = 2 := by
  have bound := Pair.capacity ok paths
  have span := Nat.mul_le_mul six two
  have few : n ≤ 6 := by
    apply Nat.le_of_not_lt
    intro many
    have a : 128 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ n by omega)
    have room := Nat.mul_le_mul (show 127 ≤ 2^n-1 by omega) (show 13 ≤ n*d+1 by omega)
    omega
  have eq : n = 6 := by omega
  rw [eq] at bound
  exact ⟨eq,by omega⟩

def six (q : Pitch := .plain) : Pair 6 where
  arms := (q.mark,448)
  bias := q.listen + 448 - q.beginAt - 10
  stamp x := marker x q
  start x := 448 + q.pos (x.val % 16)
  extra := shift 5 q
  count x := digit x 5
  pos x := q.pos (slot x)
  ready := by cases q <;> unfold Fits <;> decide +kernel
  diff := by cases q <;> decide +kernel

def travel := [false,false,false,false,true,false]

theorem achieved (q : Pitch := .plain) : (six q).all travel 2 := by
  intro f
  apply timing.mpr
  refine ⟨fun t => cell f t q,?_⟩
  intro x z hz
  change z ≤ 12 at hz
  change cell f (q.pos (slot x)+z) q = f x
  rw [cell,location _ _ _ (by omega),if_neg (by omega),(address x).2.2.2.1]

theorem sharp :
    (∃ p : Pair 6, p.all travel 2) ∧
    ∀ m j, 6 ≤ m → 2 ≤ j → ∀ q : Pair m, ∀ path, m ≤ path.length →
      q.all path j → m = 6 ∧ j = 2 := by
  exact ⟨⟨six .tight,achieved .tight⟩,fun _ _ a c _ _ hops ok => Pair.ceiling ok hops a c⟩

end Intervals

end Pinwheel.Collective.SingleBus
