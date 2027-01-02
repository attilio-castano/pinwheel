import Pinwheel.Collective.HallSlack

/-! The backward sweep marks a tight subset. At every fork choose
only forced members for the lower sweep and all possible members for the upper. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}
variable {mark tag : List Bool} {upper : Bool} {v : Nat}

inductive Mark : List Bid → List Bool → Allocation.Stream → Nat → Prop
  | nil : Mark [] [] (fun _ => False) 0
  | skip {bs : List Bid} {p : Allocation.Stream} {w : Nat} {b : Bid} {tag : List Bool} :
      Mark bs tag p w → Mark (b::bs) (false::tag) p w
  | add {bs : List Bid} {p : Allocation.Stream} {w : Nat} {b : Bid} {tag : List Bool} :
      Mark bs tag p w → Mark (b::bs) (true::tag) (either b.wants p) (b.cap+w)

def On : List Bool → Nat → Prop
  | [], _ => False
  | b::_, 0 => b
  | _::tail, k+1 => On tail k

def Below (mark tag : List Bool) := ∀ i, On mark i → On tag i

def Pick (upper : Bool) (n : Nat) (b : Bid) (x p : Allocation.Stream) :=
  if upper then Can n b x p else Include n b x p

inductive Sweep (upper : Bool) (n : Nat) :
    Allocation.Stream → List Bid → List Bool → Allocation.Stream → Nat → Prop
  | nil (x : Allocation.Stream) : Sweep upper n x [] [] (fun _ => False) 0
  | skip {x p : Allocation.Stream} {bs : List Bid} {b : Bid} {tag : List Bool} {w : Nat} :
      Sweep upper n (b.out x) bs tag p w → ¬Pick upper n b x p →
      Sweep upper n x (b::bs) (false::tag) p w
  | add {x p : Allocation.Stream} {bs : List Bid} {b : Bid} {tag : List Bool} {w : Nat} :
      Sweep upper n (b.out x) bs tag p w → Pick upper n b x p →
      Sweep upper n x (b::bs) (true::tag) (either b.wants p) (b.cap+w)

theorem Mark.cut (s : Mark bs mark p w) : Cut bs p w := by
  induction s
  · exact .nil
  · exact .skip (by assumption)
  exact .add (by assumption)

theorem Cut.label (cut : Cut bs p w) : ∃ mark, Mark bs mark p w := by
  induction cut
  · exact ⟨_,.nil⟩
  · rename_i ih
    exact ⟨_,.skip ih.choose_spec⟩
  rename_i ih
  exact ⟨_,.add ih.choose_spec⟩

theorem Sweep.marked (s : Sweep upper n x bs mark p w) : Mark bs mark p w := by
  induction s
  · exact .nil
  · exact .skip (by assumption)
  exact .add (by assumption)

theorem sweep (upper : Bool) (n : Nat) (x : Allocation.Stream) (bs : List Bid) :
    ∃ mark p w, Sweep upper n x bs mark p w := by
  induction bs generalizing x
  · exact ⟨_,_,_,.nil x⟩
  rename_i b bs ih
  obtain ⟨_,p,_,s⟩ := ih (b.out x)
  by_cases yes : Pick upper n b x p
  · exact ⟨_,_,_,s.add yes⟩
  exact ⟨_,_,_,s.skip yes⟩

theorem Sweep.tight (s : Sweep upper n x bs mark p w) (ordered : Ordered n bs) :
    Tight n x bs p w := by
  induction s
  · rw [Tight,empty,loss]
  case skip x p bs b tag w rest no ih =>
    obtain ⟨all,ord⟩ := ordered
    refine (avoid rest.marked.cut).mpr ⟨ih ord,fun yes => no ?_⟩
    cases upper
    · exact yes
    exact fun _ le => yes.covers (rest.marked.cut.gamma all) le
  rename_i x p bs b tag w rest yes ih
  obtain ⟨all,ord⟩ := ordered
  refine (select rest.marked.cut).mpr ⟨ih ord,?_⟩
  cases upper
  · exact fun _ le => Include.covers yes (rest.marked.cut.gamma all) le
  exact yes

end Pinwheel.Collective.Hall
