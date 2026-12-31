import Pinwheel.Collective.HallProbe

/-! Each job has its own private bit. Use the lower decision on
zero and the upper decision on one, with the same selected suffix. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}
variable {mark tag : List Bool} {upper : Bool} {v : Nat}
variable {s r l t h : Nat} {u : Job} {js : List Job}
variable {pref morePref : List Bool} {bit alt : Bool}

inductive Guide (n : Nat) :
    Allocation.Stream → List Bid → List Bool → List Bool → Allocation.Stream → Nat → Prop
  | nil (x : Allocation.Stream) : Guide n x [] [] [] (fun _ => False) 0
  | skip {x p : Allocation.Stream} {bs : List Bid} {b : Bid}
      {pref mark : List Bool} {bit : Bool} {w : Nat} :
      Guide n (b.out x) bs pref mark p w → ¬Pick bit n b x p →
      Guide n x (b::bs) (bit::pref) (false::mark) p w
  | add {x p : Allocation.Stream} {bs : List Bid} {b : Bid}
      {pref mark : List Bool} {bit : Bool} {w : Nat} :
      Guide n (b.out x) bs pref mark p w → Pick bit n b x p →
      Guide n x (b::bs) (bit::pref) (true::mark) (either b.wants p) (b.cap+w)

theorem Guide.marked (s : Guide n x bs pref mark p w) : Mark bs mark p w := by
  induction s
  · exact .nil
  · exact .skip (by assumption)
  exact .add (by assumption)

theorem Guide.tight (s : Guide n x bs pref mark p w) (o : Ordered n bs) :
    Tight n x bs p w := by
  induction s
  · rw [Tight,empty,loss]
  case skip x p bs b pref mark bit w rest no ih =>
    obtain ⟨all,ord⟩ := o
    refine (avoid rest.marked.cut).mpr ⟨ih ord,fun yes => no ?_⟩
    cases bit
    · exact yes
    exact fun _ le => yes.covers (rest.marked.cut.gamma all) le
  rename_i x p bs b pref mark bit w rest yes ih
  obtain ⟨all,ord⟩ := o
  refine (select rest.marked.cut).mpr ⟨ih ord,?_⟩
  cases bit
  · exact fun _ le => Include.covers yes (rest.marked.cut.gamma all) le
  exact yes

theorem guide (n : Nat) (x : Allocation.Stream) (fit : bs.length = pref.length) :
    ∃ mark p w, Guide n x bs pref mark p w := by
  induction bs generalizing x pref
  · have e : pref = [] := List.eq_nil_of_length_eq_zero fit.symm
    exact e.symm ▸ ⟨_,_,_,.nil x⟩
  rename_i b bs ih
  cases pref
  · simp at fit
  rename_i bit pref
  obtain ⟨_,p,_,rest⟩ := ih (b.out x) (pref := pref) (by simpa using fit)
  by_cases yes : Pick bit n b x p
  · exact ⟨_,_,_,rest.add yes⟩
  exact ⟨_,_,_,rest.skip yes⟩

theorem Mark.unique (a : Mark bs mark p w) (b : Mark bs mark q v) :
    q = p ∧ v = w := by
  induction a generalizing q v
  · cases b
    exact ⟨rfl,rfl⟩
  · cases b
    rename_i ih h
    exact ih h
  cases b
  rename_i ih _ _ h
  obtain ⟨rfl,rfl⟩ := ih h
  exact ⟨rfl,rfl⟩

end Pinwheel.Collective.Hall
