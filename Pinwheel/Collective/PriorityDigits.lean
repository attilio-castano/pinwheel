import Pinwheel.Collective.PriorityAlign

/-! Read the public trace as one binary integer. Non-field positions identify the winning class. -/
namespace Pinwheel.Collective.Priority

open Inhibit Election Alphabet Radix

variable {ι : Type} {g : Group ι} {s : States ι} {i j : ι}
  {n w k t x y z l b : Nat} {r : Nat → Nat}
  {p : ι → Entry}

variable {xs ys : List (Round ι)} {c : Round ι}

theorem index {u : Command ι} (as bs : List (Command ι)) (g : Group ι) (s : States ι) :
    (Anchor.seen g s (as ++ u :: bs)).testBit bs.length = true ↔
    (play g s (as ++ u :: bs)).words[as.length]? = some true := by
  induction as generalizing s
  · simp [Anchor.head,play]
  · rename_i z as ih
    rw [List.cons_append,Anchor.tailBit _ _ z (by simp; omega)]
    exact ih _

theorem record_bit (g : Group ι) (s : States ι) (xs ys : List (Round ι)) (c : Round ι) :
    (Anchor.seen g s ((xs++c::ys).map packet)).testBit ys.length = true ↔
      (actual g s (xs++c::ys)).words[xs.length]? = some true := by
  simpa [actual] using (index (u:=packet c) (xs.map packet) (ys.map packet) g s)

theorem winner (h : Active g s) (hi : i ∈ g)
    (bestAt : Live (run g s (keys (xs++c::ys))).finish i) :
    c.key i = top g (run g s (keys xs)).finish c.key := by
  induction xs generalizing s
  · have u := ((tie h hi).mp bestAt).2
    change Radix.read (c.key :: keys ys) i = (run g s (c.key :: keys ys)).words at u
    rw [answers] at u
    exact (List.cons.inj u).1
  · rename_i d xs ih
    exact ih (h.step d.key) bestAt

theorem split_bit (h : Active g s) (v : Valid g s (xs++c::ys))
    (hi : i ∈ g) (bestAt : Live (run g s (keys (xs++c::ys))).finish i)
    (member : Live (run g s (keys xs)).finish i) (e : c.field i = false) :
    (actual g s (xs++c::ys)).words[xs.length]? = some true ↔ c.key i = true := by
  rw [(preserve (Election.aligned _ _) h v).trace,← List.head?_drop,later,report,List.head?_cons,
    Option.some.injEq,election (Election.aligned _ _) (rest_valid v h) hi member e]
  rw [← winner h hi bestAt]

end Pinwheel.Collective.Priority
