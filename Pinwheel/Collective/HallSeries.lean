import Pinwheel.Collective.HallRetraction

/-! Count c or c+1 independently at each row. The measured times
implement the lexicographic retraction even with mixed preferences. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}
variable {mark tag : List Bool} {upper : Bool} {v : Nat}
variable {s r l t h : Nat} {u : Job} {js : List Job}
variable {pref morePref : List Bool} {bit alt : Bool}

inductive Series (n : Nat) : Allocation.Stream → List Job → List Bool → List Nat → Prop
  | nil (x : Allocation.Stream) : Series n x [] [] []
  | step {x : Allocation.Stream} {u : Job} {js : List Job} {ts : List Nat} {j : Nat}
      {pref : List Bool} {bit : Bool} :
      At ((u.bid n).ask x) (rank bit u.units) j →
      Series n ((u.bid n).out x) js pref ts →
      Series n x (u::js) (bit::pref) (hold (n-j) (n-u.start) (head ts) :: ts)

variable {ts : List Nat}

theorem Series.decode (run : Series n x js pref ts) (ok : Deadlines js) :
    ∃ p w, Guide n x (agenda n js) pref (read n js ts) p w ∧ Summary n js p (head ts) := by
  induction run
  · refine ⟨_,_,.nil _,?_⟩
    intro j lt _
    simp only [head]
    exact iff_of_false id (by omega)
  rename_i x u js ts j pref bit event rest ih
  obtain ⟨ord,ordered⟩ := ok
  obtain ⟨p,w,sweep,r⟩ := ih ordered
  have choose := (r.prev ord).pick (x := x) (upper := bit) event
  have live := event.1.2
  simp only [Job.bid] at live
  have fit : n-j ≤ n-u.start := by omega
  simp only [read,hold.read fit]
  by_cases yes : n-j ≤ head ts
  · simp only [decide_eq_true yes,hold,if_pos yes]
    exact ⟨_,_,sweep.add (choose.mpr yes),r.add⟩
  simp only [decide_eq_false yes,hold,if_neg yes]
  exact ⟨_,_,sweep.skip (mt choose.mp yes),r.skip⟩

theorem Series.uniform (run : Series n x js pref ts)
    (same : pref = List.replicate js.length bit) : Return bit n x js ts := by
  induction run
  · exact .nil _
  rename_i x u js ts j pref key event _ ih
  simp only [List.length_cons,List.replicate_succ,List.cons.injEq] at same
  obtain ⟨rfl,h⟩ := same
  exact .step event (ih h)

theorem Series.priority (run : Series n x js pref ts) (ok : Deadlines js) :
    ∃ p w, Mark (agenda n js) (read n js ts) p w ∧ Tight n x (agenda n js) p w ∧
      ∀ tag q v, Mark (agenda n js) tag q v → Tight n x (agenda n js) q v →
        Closer pref (read n js ts) tag := by
  obtain ⟨p,w,a,_⟩ := run.decode ok
  exact ⟨_,_,a.marked,a.tight (ok.ordered n),fun _ _ _ => a.priority⟩

end Pinwheel.Collective.Hall
