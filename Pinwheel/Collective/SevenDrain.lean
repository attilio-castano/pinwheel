import Pinwheel.Collective.SevenReplay

/-! Even the programs ending in an intentional FAULT leave both queues
drained. Check the transfer tag and RELEASE precondition as well as phase. -/
namespace Pinwheel.Collective.Seven.Forward

open Program.StreamingReady
open Machine (Circuit Ready Free)

namespace Part

variable {h : List (BitVec 2)} {a b : Bool} {k : Nat}

theorem empty (p : Part) : ∀ a b, (ref p a b 34).drained = true := by
  cases p
  · rename_i r x
    cases r <;> cases x <;> decide +kernel
  decide +kernel

theorem drained (p : Part) (a b) (late : 34 ≤ k) :
    (ref p a b k).drained = true := by
  induction late
  · exact empty p a b
  rename_i k after ih
  have bound := p.bound a b
  have eq := (all p a b k).2.2.2
  change 34 ≤ k at after
  rw [if_neg (by omega)] at eq
  rw [ref]
  cases e : p.answer a b <;> simp only [e,Bool.false_eq_true,↓reduceIte] at eq
  all_goals
    rw [Machine.simpleTick]
    simp only [Machine.latch,engine,State.enginePop,State.enginePush,State.timedOut,
      State.emittingCapture,State.captures,Machine.fill,eq]
    simp [show (Phase.fault == Phase.low) = false from rfl,
      show (Phase.fault == Phase.waiting) = false from rfl,
      show (Phase.fault == Phase.boundary) = false from rfl,
      show (Phase.completed == Phase.low) = false from rfl,
      show (Phase.completed == Phase.waiting) = false from rfl,
      show (Phase.completed == Phase.boundary) = false from rfl]
    exact ih

theorem Seen.clear (ok : Seen a b h) (p : Part) (late : 36 ≤ h.length) :
    (p.run h).drained = true := by
  obtain ⟨u,v,eq⟩ := ok.actual p (by omega)
  rw [eq]
  exact drained p a b (k := h.length-2) (by omega)

end Part

variable {s : Seat → State 1} {t : Nat}

def tag (s : Seat → State 1) (i) := (s i).transfer+1
def generation (s : Seat → State 1) (i) := (s i).generation

theorem complete (f q other) (ok : ∀ i, Free (s i)) (late : 36 ≤ t) (i) :
    Ready ((circuit f q other).run s t i) (generation s i) (tag s i) := by
  constructor
  · rw [recordsAgain f q other ok late]
    unfold status
    split <;> rfl
  rw [replay f q other ok (by omega)]
  exact ⟨(inputs f q other t).clear _ (by rw [size]; exact late),rfl,rfl⟩

def afterVote (f : Plan) (q : Trial) (other : Nat → Bool) (s : Seat → State 1)
    (t : Nat) (z : Seat → BitVec 2) (gap : Seat → List (BitVec 2)) :=
  let c := circuit f q other
  c.clear (c.run s t) (generation s) (tag s) z gap

theorem reusable (f q other) (ok : ∀ i, Free (s i)) (late : 36 ≤ t)
    (room : ∀ i, tag s i ≠ 65535#16) (z gap v w) :
    (circuit f v w).Armed (afterVote f q other s t z gap) := by
  have h := (circuit f q other).rearm (complete f q other ok late) room z gap
  intro i
  exact ⟨(h i).1, (h i).2.trans (by rw [unchanged f q other v w])⟩

theorem retired (f q other) (ok : ∀ i, Free (s i)) (late : 36 ≤ t) (z gap i) :
    let v := afterVote f q other s t z gap i
    v.generation = (s i).generation ∧ v.transfer = (s i).transfer+1 := by
  exact ((complete f q other ok late i).next ((circuit f q other).program i) (z i) (gap i)).2.2

end Pinwheel.Collective.Seven.Forward
