import Pinwheel.Collective.HallPriority

/-! Pointwise larger preferences can only enlarge the chosen certificate.
Its image equals its fixed points and equals the set of tight witnesses. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}
variable {mark tag : List Bool} {upper : Bool} {v : Nat}
variable {s r l t h : Nat} {u : Job} {js : List Job}
variable {pref morePref : List Bool} {bit alt : Bool}

theorem Pick.mono (a : Pick bit n b x p) (le : bit → alt)
    (sub : ∀ j, p j → q j) (order : Gamma n b.wants p) : Pick alt n b x q := by
  cases alt
  · cases bit
    · rcases (show Include n b x p from a) with short|⟨j,lt,win,on⟩
      · exact Or.inl short
      exact Or.inr ⟨j,lt,win,sub j on⟩
    exact False.elim (Bool.false_ne_true (le rfl))
  have yes : Can n b x p := by
    cases bit
    · exact fun _ lt => Include.covers a order lt
    exact a
  exact fun j lt live want => sub j (yes j lt live want)

theorem Guide.mono (run : Guide n x bs pref mark p w)
    (other : Guide n x bs morePref tag q v) (o : Ordered n bs)
    (le : Below pref morePref) : Below mark tag := by
  induction run generalizing morePref tag q v
  · exact fun _ h => False.elim (by simp [On] at h)
  case skip x p bs b pref mark bit w left no ih =>
    cases other
    · rename_i _ right
      exact (ih right o.2 (fun j => le (j+1))).cons (fun a => a)
    rename_i _ right
    exact (ih right o.2 (fun j => le (j+1))).cons (fun _ => rfl)
  rename_i x p bs b pref mark bit w left yes ih
  cases other
  · rename_i no right
    have sub := ih right o.2 (fun j => le (j+1))
    exact False.elim (no (yes.mono (le 0) (left.marked.cover right.marked sub)
    (left.marked.cut.gamma o.1)))
  rename_i _ right
  exact (ih right o.2 (fun j => le (j+1))).cons (fun _ => rfl)

theorem Mark.replay (a : Mark bs mark p w) (eq : Tight n x bs p w) :
    Guide n x bs mark mark p w := by
  induction a generalizing x
  · exact .nil x
  · rename_i s ih
    obtain ⟨rest,no⟩ := (avoid s.cut).mp eq
    exact (ih rest).skip no
  rename_i s ih
  obtain ⟨rest,can⟩ := (select s.cut).mp eq
  exact (ih rest).add can

theorem image (o : Ordered n bs) :
    (∃ pref, Guide n x bs pref mark p w) ↔ Mark bs mark p w ∧ Tight n x bs p w := by
  exact ⟨fun ⟨_,a⟩ => ⟨a.marked,a.tight o⟩,fun ⟨a,h⟩ => ⟨_,a.replay h⟩⟩

theorem Guide.project (a : Guide n x bs pref mark p w) (o : Ordered n bs) :
    Guide n x bs mark mark p w := by
  exact a.marked.replay (a.tight o)

end Pinwheel.Collective.Hall
