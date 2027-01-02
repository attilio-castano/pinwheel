import Pinwheel.Collective.SevenBoard

/-! Replace every raw history by two observations without
changing control or any retained field. The live sampler stages
continue to see the real wires. -/
namespace Pinwheel.Collective.Seven.Forward

open Program.StreamingReady
open Machine (tick ahead actual fill)

namespace Part

variable {p : Part} {a b : Bool} {h : List (BitVec 2)} {z : BitVec 2}
  {k : Nat} {s : State 1}

def Matches (a b : Bool) (k : Nat) (z : BitVec 2) :=
  (k = 9 → test.matches z = a) ∧ (k = 20 → test.matches z = b)

def Seen (a b : Bool) : List (BitVec 2) → Prop
  | [] => True
  | z :: h => Seen a b h ∧ Matches a b h.length z

def run (p : Part) := actual 1 p.image p.count

theorem normalize (ok : Shape p a b k s) (valid : Matches a b k z) :
    tick p.image s z = tick p.image s (raw a b k) := by
  apply Machine.Seen.tick_eq
  · intro wait
    obtain ⟨now,eq⟩ := ok.1 wait
    change s.current.guard.matches z = s.current.guard.matches _
    rw [eq]
    rcases now with rfl|rfl
    · rw [valid.1 rfl]
      cases a <;> simp [raw,test,Guard.matches,fill]
    rw [valid.2 rfl]
    cases b <;> simp [raw,test,Guard.matches,fill]
  intro _ save
  have e := captures_fields _ save
  have on : (s.current.isStream && s.current.cell.receive) = true :=
    Bool.and_eq_true_iff.mpr ⟨e.1,e.2.1⟩
  exact (Bool.false_ne_true (ok.2.1.symm.trans on)).elim

theorem late (t : 34 ≤ k) (ok : Shape p a b k s) (z) :
    Shape p a b (k+1) (tick p.image s z) := by
  obtain ⟨_,off,drive,last⟩ := ok
  have bound := p.bound a b
  rw [if_neg (by omega)] at last
  have same : p.pull a b (k+1+2) = p.pull a b (k+2) := by
    cases p
    · rename_i r x
      simp only [pull, if_pos (show (voter r x).doneAt a b ≤ k+1+2 by omega),
        if_pos (show (voter r x).doneAt a b ≤ k+2 by omega)]
    rfl
  unfold Shape
  rw [if_neg (by omega),same,← drive]
  cases e : p.answer a b <;> simp only [e,Bool.false_eq_true,↓reduceIte] at last ⊢
  all_goals simp [Machine.tick,clock,engine,Machine.fill,last,off]

theorem all (p a b k) : Shape p a b k (ref p a b k) := by
  induction k
  · exact table p a b 0
  rename_i k ih
  by_cases t : 34 ≤ k
  · rw [ref]
    exact late t ih _
  exact table p a b ⟨k+1,by omega⟩

theorem Seen.unique (ok : Seen a b h) (p : Part) :
    ahead 1 p.image p.count h = ref p a b h.length := by
  induction h
  · rfl
  rename_i z g ih
  rw [ahead,ih ok.1,normalize (all ..) ok.2,List.length_cons,ref]

theorem Seen.actual (ok : Seen a b h) (p : Part) (size : 2 ≤ h.length) :
    ∃ u v, p.run h = fill (ref p a b (h.length-2)) u v := by
  obtain _|⟨u,h⟩ := h
  · contradiction
  obtain _|⟨v,g⟩ := h
  · contradiction
  refine ⟨u,v,?_⟩
  rw [run,Machine.shift,ok.1.1.unique]
  rfl

theorem Seen.prediction (ok : Seen a b h) (p : Part) (size : 2 ≤ h.length) :
    (p.run h).pins = Echo.wire (p.pull a b h.length) ∧
    (if h.length < p.doneAt a b then (p.run h).phase.busy = true
     else (p.run h).phase = (if p.answer a b then .completed else .fault)) := by
  obtain ⟨u,v,e⟩ := ok.actual p size
  rw [e]
  have shape := (all p a b (h.length-2)).2.2
  rw [Nat.sub_add_cancel size] at shape
  exact shape

theorem Seen.finished (ok : Seen a b h) (p : Part) (end' : 36 ≤ h.length) :
    ((p.run h).phase == Phase.completed) = p.answer a b := by
  have last := (ok.prediction p (by omega)).2
  have bound := p.bound a b
  rw [if_neg (by omega)] at last
  rw [last]
  cases p.answer a b <;> rfl

end Part

end Pinwheel.Collective.Seven.Forward
