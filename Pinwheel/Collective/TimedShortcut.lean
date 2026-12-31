import Pinwheel.Collective.TimedProduct

/-! An alternative with no internal dates is a collection of
shortcuts. It can share a bus with either adjacent decision. -/
namespace Pinwheel.Collective.Timed

open Classical Skew
variable {a b c : Plan} {word : Line} {g h : Group} {v : Veto}
variable {s t u j i r k l d m q : Nat}
variable {lo base mid hi n w : Nat} {P Q : Prop}

def Plan.choice (a b : Plan) (n w : Nat) :=
  if n = 0 ∨ w = 0 then a.splice b else a.series b

theorem Plan.choice_cost (a b : Plan) (n w : Nat) :
    (a.choice b n w).depth = a.depth + b.depth + (if n = 0 ∨ w = 0 then 0 else 1) ∧
    (a.choice b n w).sends = a.sends ++ b.sends := by
  unfold choice
  split
  · exact a.splice_cost b
  exact a.series_cost b

theorem shortcuts (left : Correct a word lo base n hi P)
    (right : Correct b word lo mid w hi Q) (one : Runs word a s u) (two : Runs word b u j)
    (first : P → j ≤ u) (last : Q → j = hi) :
    Runs word (a.choice b n w) s j := by
  unfold Plan.choice
  split
  · rename_i simple
    apply one.splice two
    intro i gt le only
    have no : ¬P := fun p => (Nat.not_lt_of_le (first p)) (Nat.lt_of_lt_of_le gt le)
    rcases simple with l|r
    · exact (left.flat l).2 no i
    obtain ⟨depth,miss⟩ := right.flat r
    by_cases yes : Q
    · exact left.bound.ends (by simp only [only depth,last yes,Nat.le_refl])
    have stay := two.unique (fixed (a := b) (miss yes u))
    omega
  exact one.series two

theorem Correct.either (left : Correct a word lo base n hi P)
    (right : Correct b word lo (base+n) w hi Q) :
    Correct (a.choice b n w) word lo base (n+w) hi (P ∨ Q) := by
  have last := right.room
  obtain ⟨cost,sends⟩ := a.choice_cost b n w
  refine ⟨left.start,by omega,?_,?_,?_⟩
  · rw [sends]
    exact left.bound.append right.bound
  · intro zero
    obtain ⟨da,ea⟩ := left.flat (by omega)
    obtain ⟨db,eb⟩ := right.flat (by omega)
    refine ⟨by rw [cost,da,db,if_pos (by omega)],?_⟩
    intro no i
    rw [sends,clear_both]
    exact ⟨ea (fun h => no (.inl h)) i,eb (fun h => no (.inr h)) i⟩
  intro s l r
  obtain ⟨u,one,ans⟩ := left.works s l r
  rcases ans with ⟨yes,rfl⟩|⟨no,le⟩
  · have stay := fixed (a := b) (word := word) (right.bound.ends (Nat.le_refl _))
    exact ⟨_,shortcuts left right one stay (fun _ => Nat.le_refl _) (fun _ => rfl),
      .inl ⟨.inl yes,rfl⟩⟩
  obtain ⟨j,two,ans⟩ := right.works u (Nat.le_trans l one.up) le
  refine ⟨j,shortcuts left right one two (fun h => False.elim (no h)) ?_,?_⟩
  · exact fun h => ans.elim And.right fun a => False.elim (a.1 h)
  rcases ans with ⟨yes,eq⟩|⟨bad,lt⟩
  · exact .inl ⟨.inr yes,eq⟩
  exact .inr ⟨fun h => h.elim no bad,by omega⟩

end Pinwheel.Collective.Timed
