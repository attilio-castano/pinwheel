import Pinwheel.Collective.TimedPlan

/-! Connect two chains in series or put the last group of the
first on the same net as the first group of the second. -/
namespace Pinwheel.Collective.Timed

open Classical Skew
variable {a b c : Plan} {word : Line} {g h : Group} {v : Veto}
variable {s t u j i r k l d m q : Nat}

def Plan.series : Plan → Plan → Plan
  | .one g, b => .next g b
  | .next g a, b => .next g (a.series b)

def Plan.attach (g : Group) : Plan → Plan
  | .one h => .one (g++h)
  | .next h b => .next (g++h) b

def Plan.splice : Plan → Plan → Plan
  | .one g, b => b.attach g
  | .next g a, b => .next g (a.splice b)

theorem Plan.series_cost (a b : Plan) :
    (a.series b).depth = a.depth + b.depth + 1 ∧
    (a.series b).sends = a.sends ++ b.sends := by
  induction a
  · simp [series,depth,sends]
  rename_i g a ih
  simp only [series,depth,sends,ih.1,ih.2,List.append_assoc,and_true]
  omega

theorem Plan.splice_cost (a b : Plan) :
    (a.splice b).depth = a.depth + b.depth ∧
    (a.splice b).sends = a.sends ++ b.sends := by
  induction a
  · cases b <;> simp [splice,attach,depth,sends]
  rename_i g a ih
  simp only [splice,depth,sends,ih.1,ih.2,List.append_assoc,and_true]
  omega

theorem Runs.series (left : Runs word a s u) (right : Runs word b u j) :
    Runs word (a.series b) s j := by
  induction left
  · exact .next (by assumption) right
  rename_i pass _ ih
  exact .next pass (ih right)

theorem clear_both : free word (g++h) i ↔ free word g i ∧ free word h i := by
  simp [free]
  grind

theorem Pass.fuse (left : Pass word g s u) (right : Pass word h u j)
    (safe : u < j → free word g j) : Pass word (g++h) s j := by
  refine ⟨Nat.le_trans left.up right.up,clear_both.mpr ⟨?_,right.clear⟩,?_⟩
  · rcases Nat.eq_or_lt_of_le right.up with rfl|lt
    · exact left.clear
    exact safe lt
  intro i lo hi ok
  rcases Nat.lt_or_ge i u with lt|le
  · exact left.blocked i lo lt (clear_both.mp ok).1
  exact right.blocked i le hi (clear_both.mp ok).2

theorem Runs.attach (left : Pass word g s u) (right : Runs word b u j)
    (safe : ∀ i, u < i → i ≤ j → (b.depth = 0 → i = j) → free word g i) :
    Runs word (b.attach g) s j := by
  cases right
  · rename_i pass
    exact .one (left.fuse pass (fun lt => safe _ lt (Nat.le_refl _) (fun _ => rfl)))
  rename_i step tail
  exact .next (left.fuse step (fun lt => safe _ lt tail.up (by simp [Plan.depth]))) tail

theorem Runs.splice (left : Runs word a s u) (right : Runs word b u j)
    (safe : ∀ i, u < i → i ≤ j → (b.depth = 0 → i = j) → free word a.sends i) :
    Runs word (a.splice b) s j := by
  induction left
  · exact Runs.attach (by assumption) right safe
  rename_i step _ ih
  exact .next step (ih right fun i lo hi z => (clear_both.mp (safe i lo hi z)).2)

end Pinwheel.Collective.Timed
