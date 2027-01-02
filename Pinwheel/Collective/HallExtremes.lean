import Pinwheel.Collective.HallMark

/-! Both extremes exist. Every intermediate tight witness lies
between them, independently of the numerical demands. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}
variable {mark tag : List Bool} {upper : Bool} {v : Nat}

theorem Below.cons {s t : Bool} (sub : Below mark tag) (le : s → t) :
    Below (s::mark) (t::tag) := by
  intro i
  cases i
  · exact le
  exact sub _

theorem Mark.cover (s : Mark bs mark p w) (t : Mark bs tag q v) (sub : Below mark tag)
    (j : Nat) (yes : p j) : q j := by
  induction s generalizing tag q v
  · exact False.elim yes
  case skip bs p w b mark rest ih =>
    cases t
    · rename_i small
      exact ih small (fun i => sub (i+1)) yes
    rename_i big
    exact Or.inr (ih big (fun i => sub (i+1)) yes)
  rename_i bs p w b mark rest ih
  cases t
  · exact False.elim (Bool.false_ne_true (sub 0 rfl))
  rename_i big
  exact Or.imp_right (ih big (fun i => sub (i+1))) yes

theorem Sweep.least (s : Sweep false n x bs mark p w) (t : Mark bs tag q v)
    (tight : Tight n x bs q v) : Below mark tag := by
  induction s generalizing tag q v
  · exact fun _ h => False.elim (by simp [On] at h)
  case skip x p bs b mark w rest _ ih =>
    cases t
    · rename_i r
      exact (ih r ((avoid r.cut).mp tight).1).cons (fun h => h)
    rename_i r
    exact (ih r ((select r.cut).mp tight).1).cons (fun _ => rfl)
  rename_i x p bs b mark w rest yes ih
  cases t
  · rename_i r
    obtain ⟨ts,no⟩ := (avoid r.cut).mp tight
    apply False.elim
    apply no
    rcases (show Include n b x p from yes) with lt|⟨j,lt,win,on⟩
    · exact Or.inl lt
    exact Or.inr ⟨j,lt,win,rest.marked.cover r (ih r ts) _ on⟩
  rename_i r
  exact (ih r ((select r.cut).mp tight).1).cons (fun _ => rfl)

theorem Sweep.greatest (s : Sweep true n x bs mark p w) (t : Mark bs tag q v)
    (tight : Tight n x bs q v) : Below tag mark := by
  induction s generalizing tag q v
  · cases t
    intro i
    simp [On]
  case skip x p bs b mark w rest no ih =>
    cases t
    · rename_i r
      exact (ih r ((avoid r.cut).mp tight).1).cons (fun h => h)
    rename_i r
    obtain ⟨ts,yes⟩ := (select r.cut).mp tight
    apply False.elim
    exact no (show Can n b x p from fun j lt live on =>
    r.cover rest.marked (ih r ts) _ (yes j lt live on))
  rename_i x p bs b mark w rest _ ih
  cases t
  · rename_i r
    exact (ih r ((avoid r.cut).mp tight).1).cons (fun _ => rfl)
  rename_i r
  exact (ih r ((select r.cut).mp tight).1).cons (fun _ => rfl)

end Pinwheel.Collective.Hall
