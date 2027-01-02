import Pinwheel.Collective.SevenReuse

/-! With fixed images and instantaneous wires, a history of successful
releases can distinguish the initial launch. It cannot distinguish
subsequent launches under the same stimulus except via host tags. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady

namespace Circuit

variable {ι : Type} {a : Nat} (c : Circuit ι) {s r : ι → State a}

/-- The hypotheses visible at a common launch following RELEASE. -/
def Armed (s : ι → State a) :=
  ∀ i, Free (s i) ∧ (s i).pins = (c.program i).idle

def Like (s r : ι → State a) (t : Nat) := ∀ i,
  c.run s t i = stamp (c.run r t i) (s i).generation ((s i).transfer+1)

theorem prior (ok : c.Armed s) :
    c.raw s 0 = c.wire 0 (fun i => (c.program i).idle) := by
  unfold raw sample
  rw [run,funext (fun i => (ok i).2)]

theorem base (left : c.Armed s) (right : c.Armed r) : c.Like s r 2 := by
  intro i
  change resume (c.program i) (s i) (c.count i) [c.raw s 1 i,c.raw s 0 i] =
    stamp (resume (c.program i) (r i) (c.count i) [c.raw r 1 i,c.raw r 0 i]) _ _
  rw [(left i).1.same,(right i).1.same,c.prior left,c.prior right,
    c.wireOne (fun i => (left i).1),c.wireOne (fun i => (right i).1)]
  rfl

theorem later {t : Nat} (same : c.Like s r (t+1)) : c.Like s r (t+2) := by
  intro i
  have pins : (fun i => (c.run s (t+1) i).pins) = (fun i => (c.run r (t+1) i).pins) := by
    funext j
    rw [same j]
    rfl
  have wires : c.raw s (t+1) = c.raw r (t+1) := congrArg (c.wire (t+1)) pins
  rw [c.follows,c.follows,wires,same i,stamp_step]

theorem repeatable (left : c.Armed s) (right : c.Armed r) (t) (late : 2 ≤ t) :
    c.Like s r t := by
  induction late
  · exact c.base left right
  rename_i t late ih
  cases t
  · contradiction
  exact c.later ih

def clear (v : ι → State a) (g k : ι → BitVec 16) (z : ι → BitVec 2)
    (gap : ι → List (BitVec 2)) (i) :=
  rest (c.program i) (step (c.program i) (release (g i) (k i) (z i)) (v i)) (gap i)

theorem rearm {v : ι → State a} {g k} (ok : ∀ i, Ready (v i) (g i) (k i))
    (room : ∀ i, k i ≠ 65535#16) (z gap) : c.Armed (c.clear v g k z gap) := by
  intro i
  have ret := (ok i).next (c.program i) (z i) (gap i)
  exact ⟨ret.available.mpr (room i),ret.2.1⟩

end Circuit

end Pinwheel.Collective.Seven.Machine
