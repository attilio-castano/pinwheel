import Pinwheel.Collective.StandingsInterface

/-! For the local reference, add a waiting member immediately after the observed winners. -/
namespace Pinwheel.Collective.Standings

open Duplex (Action Pair States Phase Offer payD payR vote next play off offers initial full empty)
open Inhibit (Group Counter plus)

variable {ι : Type} {g : Group ι} {s : States ι} {u : Action ι} {w v : List (Action ι)}
  {i j : ι} {k n m t x y z : Nat}
variable {a b c h : Field ι} {p q : Column ι} {xs ys : List (Column ι)}
  {zs : List Nat}
variable {f : ι → Nat} {d : Nat} {rs : List (List (Column ι))}
variable {us vs : List (Field ι)}
variable {β : Type} {emit : β → List (Column ι)} {price : β → Nat → Nat} {ls : List β}
variable {allLive : Bool} {bs cs : List Bool} {v1 : Nat → Nat}

def provisional (zs : List Nat) (x k : Nat) :=
  (zs.take (min k (zs.idxOf x))) ++ [x]

def estimate (zs : List Nat) (x k n : Nat) := prefixRank (provisional zs x k) x n

def prior (g : Group ι) (c a : Field ι) (us : List (Field ι)) (i : ι) (k n : Nat) :=
  estimate (listOf g c a us) (label us i) k n

theorem self : x ∈ provisional zs x k := by
  simp [provisional]

theorem former (h : zs.Pairwise (· > ·)) (m : x ∈ zs)
    (b : y ∈ zs.take (min k (zs.idxOf x))) : x < y := by
  have a := List.idxOf_lt_length_iff.mpr m
  obtain ⟨j,lt,rfl⟩ := List.mem_take_iff_getElem.mp b
  have e := List.pairwise_iff_getElem.mp h j (zs.idxOf x) (by omega) a (by omega)
  rw [List.getElem_idxOf] at e
  exact e

theorem sortedPrefix (h : zs.Pairwise (· > ·)) (m : x ∈ zs) :
    (provisional zs x k).Pairwise (· > ·) := by
  rw [provisional,List.pairwise_append]
  refine ⟨h.take,by simp,?_⟩
  intro y a z b
  rw [List.mem_singleton.mp b]
  exact former h m a

theorem prefixFit (fit : ∀ y ∈ zs, y < 2^d) (m : x ∈ zs) :
    ∀ y ∈ provisional zs x k, y < 2^d := by
  intro y h
  rcases List.mem_append.mp h with l|r
  · exact fit y (List.mem_of_mem_take l)
  · rw [List.mem_singleton.mp r]
    exact fit x m

theorem lastOne (h : zs.Pairwise (· > ·)) (m : x ∈ zs) :
    rank (provisional zs x k) x = (provisional zs x k).length := by
  have a : x ∉ zs.take (min k (zs.idxOf x)) := fun b => Nat.lt_irrefl x (former h m b)
  rw [rank,provisional,List.idxOf_append,if_neg a]
  simp

theorem provisionalSize (m : x ∈ zs) :
    (provisional zs x k).length = min (rank zs x) (k+1) := by
  have a := List.idxOf_lt_length_iff.mpr m
  simp only [provisional,rank,List.length_append,List.length_take,List.length_singleton]
  omega

theorem finishEarly (m : x ∈ zs) (w : rank zs x ≤ k) :
    provisional zs x k = zs.take (rank zs x) := by
  have a := List.idxOf_lt_length_iff.mpr m
  unfold rank at w ⊢
  rw [List.take_succ_eq_append_getElem a,List.getElem_idxOf,provisional,Nat.min_eq_right (by omega)]

theorem notYet (w : ¬rank zs x ≤ k) : provisional zs x k = zs.take k ++ [x] := by
  unfold rank at w
  rw [provisional,Nat.min_eq_left (by omega)]

theorem clip (m : x ∈ zs) :
    (provisional zs x k).take k = (zs.take (rank zs x)).take k := by
  by_cases w : rank zs x ≤ k
  · rw [finishEarly m w]
  · have a := List.idxOf_lt_length_iff.mpr m
    have b : k ≤ zs.length := by unfold rank at w; omega
    rw [notYet w,List.take_append_of_le_length (by rw [List.length_take]; omega),List.take_take,List.take_take]
    rw [Nat.min_self,Nat.min_eq_left (by omega)]

theorem status (h : zs.Pairwise (· > ·)) (m : x ∈ zs) :
    estimate zs x k n + (decide (rank zs x ≤ k)).toNat =
      ((zs.take (min (rank zs x) k)).countP fun y => agree x y n) + 1 := by
  rw [estimate,prefixRank,lastOne h m,List.take_length]
  by_cases w : rank zs x ≤ k
  · rw [finishEarly m w,Nat.min_eq_left w,decide_eq_true w,Bool.toNat_true]
  · rw [notYet w,Nat.min_eq_right (by omega),decide_eq_false w,List.countP_append]
    simp [agree]

end Pinwheel.Collective.Standings
