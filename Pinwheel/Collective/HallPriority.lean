import Pinwheel.Collective.HallGuide

/-! A preferred bit wins unless an already decided suffix makes it
impossible. This is reverse lexicographic priority on agreement. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}
variable {mark tag : List Bool} {upper : Bool} {v : Nat}
variable {s r l t h : Nat} {u : Job} {js : List Job}
variable {pref morePref : List Bool} {bit alt : Bool}

/-- Compare agreements from the last position backward. -/
def Closer : List Bool → List Bool → List Bool → Prop
  | [], [], [] => True
  | b::pref, x::mark, y::tag =>
    if mark = tag then b = x ∨ x = y else Closer pref mark tag
  | _, _, _ => False

theorem Closer.cons {rb : Bool} (tail : Closer pref mark tag)
    (best : mark = tag → bit = alt ∨ alt = rb) :
    Closer (bit::pref) (alt::mark) (rb::tag) := by
  rw [Closer]
  split
  · exact best (by assumption)
  exact tail

theorem Guide.priority (a : Guide n x bs pref mark p w)
    (b : Mark bs tag q v) (eq : Tight n x bs q v) : Closer pref mark tag := by
  induction a generalizing tag q v
  · cases b
    trivial
  case skip x p bs b pref mark bit w rest no ih =>
    cases b
    · rename_i sub
      exact (ih sub ((avoid sub.cut).mp eq).1).cons (fun _ => Or.inr rfl)
    rename_i sub
    obtain ⟨tight,can⟩ := (select sub.cut).mp eq
    apply (ih sub tight).cons
    rintro rfl
    obtain ⟨rfl,rfl⟩ := rest.marked.unique sub
    cases bit
    · exact Or.inl rfl
    exact False.elim (no can)
  rename_i x p bs b pref mark bit w rest yes ih
  cases b
  · rename_i sub
    obtain ⟨tight,no⟩ := (avoid sub.cut).mp eq
    apply (ih sub tight).cons
    rintro rfl
    obtain ⟨rfl,rfl⟩ := rest.marked.unique sub
    cases bit
    · exact False.elim (no yes)
    exact Or.inl rfl
  rename_i sub
  exact (ih sub ((select sub.cut).mp eq).1).cons (fun _ => Or.inr rfl)

theorem Closer.antisym (a : Closer pref mark tag) (b : Closer pref tag mark) : mark = tag := by
  induction pref generalizing mark tag
  · cases mark <;> cases tag <;> simp_all [Closer]
  rename_i bit pref ih
  cases mark
  · exact False.elim (by cases tag <;> exact a)
  cases tag
  · exact False.elim a
  rename_i x xs y ys
  rw [Closer] at a b
  by_cases same : xs = ys
  · subst xs
    simp at a b
    grind
  exact False.elim (same (ih (by rwa [if_neg same] at a) (by rwa [if_neg (Ne.symm same)] at b)))

theorem Closer.same (a : Closer tag mark tag) : mark = tag := by
  induction tag generalizing mark
  · cases mark
    · rfl
    exact False.elim a
  rename_i bit tag ih
  cases mark
  · exact False.elim a
  rename_i x xs
  rw [Closer] at a
  split at a
  · grind
  exact False.elim (‹xs ≠ tag› (ih a))

theorem Guide.fixed (a : Guide n x bs pref mark p w) (b : Mark bs pref q v)
    (eq : Tight n x bs q v) : mark = pref := by
  exact (a.priority b eq).same

end Pinwheel.Collective.Hall
