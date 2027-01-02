import Pinwheel.Collective.StandingsRetire

/-! The sorted reference is a specification. No controller enumerates the key space. -/
namespace Pinwheel.Collective.Standings

open Duplex (Action Pair States Phase Offer payD payR vote next play off offers initial full empty)
open Inhibit (Group Counter plus)

variable {ι : Type} {g : Group ι} {s : States ι} {u : Action ι} {w v : List (Action ι)}
  {i j : ι} {k n m t x y z : Nat}
variable {a b c h : Field ι} {p q : Column ι} {xs ys : List (Column ι)}
  {zs : List Nat}

def enter (g : Group ι) (c a : Field ι) := next g (load c a) initial

def roster (g : Group ι) (c a : Field ι) (d : Nat) (f : ι → Nat) :=
  (List.range (2^d)).reverse.filter fun n => g.any fun i => c i && a i && f i == n

def Same (d : Nat) (f : ι → Nat) (xs : List (Column ι)) :=
  xs.length = d ∧ ∀ i, score xs i = f i

def Aligned (d : Nat) (f : ι → Nat) (rs : List (List (Column ι))) :=
  ∀ xs ∈ rs, Same d f xs

structure Table (g : Group ι) (c : Field ι) (s : States ι) (f : ι → Nat)
    (zs : List Nat) : Prop where
  clean : Boundary g c s
  order : zs.Pairwise (· > ·)
  contains : ∀ n, n ∈ zs ↔ ∃ i, Member g c i ∧ Live s i ∧ f i = n

variable {f : ι → Nat} {d : Nat} {rs : List (List (Column ι))}

theorem entered (hi : Member g c i) : Live (enter g c a) i ↔ a i = true := by
  cases h : a i <;> simp [Live,enter,start hi,h]

theorem roster_mem (fit : ∀ i, f i < 2^d) :
    n ∈ roster g c a d f ↔ ∃ i, Member g c i ∧ a i = true ∧ f i = n := by
  simp [roster,Member]
  grind

theorem loaded (fit : ∀ i, f i < 2^d) : Table g c (enter g c a) f (roster g c a d f) := by
  constructor
  · intro i hi
    cases e : a i <;> simp [Live,Early,enter,start hi,e]
  · exact List.Pairwise.filter _ (List.pairwise_reverse.mpr List.pairwise_lt_range)
  · intro n
    rw [roster_mem fit]
    exact exists_congr fun i => and_congr_right fun hi => and_congr_left' (entered hi).symm

theorem Table.absent (t : Table g c s f []) : ¬Active g c s := by
  rintro ⟨i,hi,l⟩
  exact List.not_mem_nil ((t.contains _).mpr ⟨i,hi,l,rfl⟩)

theorem Table.first (t : Table g c s f (n::zs)) :
    ∃ i, Member g c i ∧ Live s i ∧ f i = n := by
  exact (t.contains n).mp List.mem_cons_self

theorem Table.on (t : Table g c s f (n::zs)) : Active g c s := by
  obtain ⟨i,hi,l,_⟩ := t.first
  exact ⟨i,hi,l⟩

theorem Table.max (t : Table g c s f (n::zs)) (e : Same d f xs) :
    best g c s xs = n := by
  obtain ⟨i,hi,l,h⟩ := t.first
  have low := upper (xs:=xs) hi l
  rw [e.2,h] at low
  obtain ⟨j,hj,k,b⟩ := attained t.on xs
  rw [e.2] at b
  rcases List.mem_cons.mp ((t.contains _).mpr ⟨j,hj,k,b⟩) with r|r
  · exact r
  · exact False.elim ((Nat.not_lt.mpr low) ((List.pairwise_cons.mp t.order).1 _ r))

theorem Table.shift (t : Table g c s f zs) (e : Same d f xs) :
    Table g c (out g c s xs) f zs.tail := by
  refine ⟨boundary,t.order.tail,?_⟩
  intro m
  cases zs
  · simp only [List.tail_nil,List.not_mem_nil,false_iff]
    rintro ⟨i,hi,l,_⟩
    exact t.absent ⟨i,hi,((nextRound t.clean hi).mp l).1⟩
  rename_i n zs
  have lt := (List.pairwise_cons.mp t.order).1
  constructor
  · intro b
    obtain ⟨i,hi,l,h⟩ := (t.contains m).mp (List.mem_cons_of_mem _ b)
    refine ⟨i,hi,(nextRound t.clean hi).mpr ⟨l,?_⟩,h⟩
    rw [e.2,h,t.max e]
    exact Nat.ne_of_lt (lt m b)
  · rintro ⟨i,hi,l,h⟩
    obtain ⟨k,z⟩ := (nextRound t.clean hi).mp l
    rw [e.2,h,t.max e] at z
    exact (List.mem_cons.mp ((t.contains m).mpr ⟨i,hi,k,h⟩)).resolve_left z

end Pinwheel.Collective.Standings
