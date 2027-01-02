import Pinwheel.Collective.ElectionRun

/-! Every field answers a query on the winners of exactly the priority prefix tested so far. -/
namespace Pinwheel.Collective.Election

open Inhibit Radix

variable {ι : Type} {i j : ι} {g : Group ι} {s r : States ι}
  {c : Round ι} {xs ys : List (Round ι)} {t n k : Nat}

theorem rest_valid (v : Valid g r (xs++ys)) (h : Active g r) :
    Valid g (run g r (keys xs)).finish ys := by
  induction xs generalizing r
  · exact v
  rename_i c xs ih
  rw [List.cons_append] at v
  exact ih (v.tail h) (h.step c.key)

theorem later (g : Group ι) (r : States ι) (xs ys : List (Round ι)) :
    (report g r (xs++ys)).drop xs.length = report g (run g r (keys xs)).finish ys := by
  induction xs generalizing r
  · rfl
  rename_i c xs ih
  rw [List.cons_append,report,List.length_cons,List.drop_succ_cons,ih]
  rfl

theorem report_at (h : Active g s) (v : Valid g s (xs++c::ys)) :
    (actual g s (xs++c::ys)).words[xs.length]? = some true ↔
      ∃ j ∈ g, Live s j ∧ score (keys xs) j = best g s (keys xs) ∧
        (packet c).offer j = true := by
  rw [(preserve (aligned _ _) h v).trace,← List.head?_drop,later,report,List.head?_cons,
    Option.some.injEq,(aligned _ _).says]
  apply exists_congr
  intro j
  by_cases hj : j ∈ g
  · rw [tied h hj,and_assoc]
  · simp [hj]

theorem flags_at (h : Active g s) (v : Valid g s (xs++c::ys)) (hi : i ∈ g)
    (li : Live s i) (first : score (keys xs) i = best g s (keys xs))
    (e : c.field i = true) :
    (actual g s (xs++c::ys)).words[xs.length]? = some true ↔
      ∃ j ∈ g, Live s j ∧ score (keys xs) j = best g s (keys xs) ∧ c.flag j = true := by
  have won := (tied h hi).mpr ⟨li,first⟩
  rw [(preserve (aligned _ _) h v).trace,← List.head?_drop,later,report,List.head?_cons,
    Option.some.injEq,field (aligned _ _) (rest_valid v h) hi won e]
  apply exists_congr
  intro j
  by_cases hj : j ∈ g
  · rw [tied h hj,and_assoc]
  · simp [hj]

end Pinwheel.Collective.Election
