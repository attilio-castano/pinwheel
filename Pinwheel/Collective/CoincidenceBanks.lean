import Pinwheel.Collective.CoincidencePlan

/-! Map every two-contact query to its pair of lists of rectangles. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot)
open Standings (Field Member Column)
open Duplex (Pair Offer Action play initial full empty)
open Checkpoint (awake count)
variable {ι : Type} {g : List ι} {i : ι} {a c o : Field ι} {τ : ι → Box}
  {q : Poll ι} {qs : List (Poll ι)} {s : Offer}
variable {n d j : Nat} {x y : Label} {b : Banks} {bs : List Banks}

def team (q : Poll ι) (s : Offer) (i : ι) := q.who i == s

def assigned (g : List ι) (τ : ι → Box) (q : Poll ι) (s : Offer) :=
  (g.filter (team q s)).map τ

def collect (g : List ι) (τ : ι → Box) (q : Poll ι) : Banks :=
  ⟨assigned g τ q .left,assigned g τ q .right⟩

def panel (g : List ι) (τ : ι → Box) (qs : List (Poll ι)) :=
  qs.map (collect g τ)

def Dedicated (g : List ι) (o : Field ι) (qs : List (Poll ι)) :=
  ∀ q ∈ qs, q.select = full ∧ ∀ i ∈ g, q.who i ≠ .silent → o i = true

theorem voted (ns : s ≠ .silent) (d : ∀ i ∈ g, q.who i ≠ .silent → o i = true)
    (h : ∀ i, Member g o i → a i = (τ i).holds x y) :
    bank g a q s = Rectangle.active (assigned g τ q s) x y := by
  apply Bool.eq_iff_iff.mpr
  simp only [bank,Rectangle.active,assigned,List.any_eq_true,List.any_map,List.any_filter,
    team,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨i,m,u,t⟩
    exact ⟨i,m,t,(h i ⟨m,d i m (t ▸ ns)⟩).symm.trans u⟩
  rintro ⟨i,m,t,u⟩
  exact ⟨i,m,(h i ⟨m,d i m (t ▸ ns)⟩).trans u,t⟩

theorem selected (d : Dedicated g o qs) (e : q ∈ qs)
    (h : ∀ i, Member g o i → a i = (τ i).holds x y) :
    pass g a q = hit (collect g τ q) x y := by
  obtain ⟨u,v⟩ := d q e
  rw [pass,u]
  exact congr (congrArg Bool.and (voted (s:=.left) (by decide) v h))
    (voted (s:=.right) (by decide) v h)

theorem charged (d : Dedicated g o qs)
    (h : ∀ i, Member g o i → a i = (τ i).holds x y) :
    active g a qs = count (Rectangle.votesOf ((panel g τ qs).map pairs) x y) := by
  have e : Rectangle.votesOf ((panel g τ qs).map pairs) x y = qs.map (pass g a) := by
    simp only [Rectangle.votesOf,panel,List.map_map]
    apply List.map_eq_map_iff.mpr
    intro q u
    exact bothYes.trans (selected d u h).symm
  rw [e]
  simp [active,count,List.countP_map]

end Pinwheel.Collective.Coincidence
