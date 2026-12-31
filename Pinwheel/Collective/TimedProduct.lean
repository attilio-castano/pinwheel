import Pinwheel.Collective.TimedContract

/-! Fuse the boundary of adjacent factors. A failed first factor
remains strictly before every active interval of the second. -/
namespace Pinwheel.Collective.Timed

open Classical Skew
variable {a b c : Plan} {word : Line} {g h : Group} {v : Veto}
variable {s t u j i r k l d m q : Nat}
variable {lo base mid hi n w : Nat} {P Q : Prop}

theorem Correct.both (left : Correct a word lo base n mid P)
    (right : Correct b word mid mid w hi Q)
    (splitAt : mid = base+n+1) :
    Correct (a.splice b) word lo base (n+w+1) hi (P ∧ Q) := by
  have start := left.start
  have last := right.room
  refine ⟨start,by omega,?_,by omega,?_⟩
  · rw [(a.splice_cost b).2]
    exact (left.bound.grow (Nat.le_refl _) (by omega)).append
      (right.bound.grow (by omega) (Nat.le_refl _))
  intro s l r
  obtain ⟨u,one,ans⟩ := left.works s l r
  rcases ans with ⟨yes,rfl⟩|⟨no,fail⟩
  · obtain ⟨j,two,ans⟩ := right.works _ (Nat.le_refl _) (Nat.le_refl _)
    refine ⟨j,one.splice two (fun i gt _ _ => left.bound.ends (by omega)),?_⟩
    rcases ans with ⟨ok,eq⟩|⟨bad,lt⟩
    · exact .inl ⟨⟨yes,ok⟩,eq⟩
    exact .inr ⟨fun h => bad h.2,by omega⟩
  have stay := fixed (word := word) (a := b) (i := u) (right.bound.early (by omega))
  exact ⟨u,one.splice stay (by intros; omega),.inr ⟨fun h => no h.1,by omega⟩⟩

end Pinwheel.Collective.Timed
