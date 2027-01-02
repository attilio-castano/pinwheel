import Pinwheel.Collective.StandingsVisits

/-! Given the scores and a port's own effective marks, nothing else about the marks affects its balances. -/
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

def rates (x : Nat) (m : List Bool) (y : Nat) := weight (near x y) m

def record (g : Group ι) (w : List (Action ι)) (i : ι) :=
  (rLeft g w i,dLeft g w i)

def questionsAt (i : ι) (rs : List (List (Column ι))) := rs.map (flags false i)

variable {qs : List (List (Column ι))}

theorem arbitrary (hi : Member g c i) (e : Aligned d f rs) :
    Tariff g c i d f id (fun xs => rates (f i) (flags false i xs)) rs := by
  refine ⟨e,?_⟩
  intro xs x s l
  simpa [count,(e xs x).2,rates] using measured (xs:=xs) (allLive:=false) hi l

theorem fees (fit : ∀ i, f i < 2^d) (hi : Member g c i) (yes : a i = true)
    (e : Aligned d f rs) :
    let w := tape c a rs
    let zs := roster g c a d f
    rLeft g w i + dLeft g w i + (decide (rank zs (f i) ≤ rs.length)).toNat =
      w.length + totalCost (rates (f i)) (questionsAt i rs) zs (f i) := by
  have a := fromBalances fit hi yes (arbitrary hi e)
  dsimp only at a ⊢
  rw [List.map_id] at a
  rw [a,totalCost,totalCost,questionsAt,←List.map_take,List.zipWith_map_left]

theorem sameRanks (fit : ∀ i, f i < 2^d) (hi : Member g c i) (yes : a i = true)
    (e : Aligned d f rs) (e' : Aligned d f qs)
    (marks : questionsAt i rs = questionsAt i qs) :
    record g (tape c a rs) i = record g (tape c a qs) i := by
  have n : rs.length = qs.length := by simpa [questionsAt] using congrArg List.length marks
  have len : (tape c a rs).length = (tape c a qs).length := by simp [tape,lengths e,lengths e',n]
  have x := fees fit hi yes e
  have y := fees fit hi yes e'
  dsimp only at x y
  have dh : dLeft g (tape c a rs) i = dLeft g (tape c a qs) i := by
    rw [detectors fit hi yes e,detectors fit hi yes e',n]
  rw [marks,len,n,dh] at x
  simp only [record,dh,Prod.mk.injEq]
  exact ⟨by omega,trivial⟩

end Pinwheel.Collective.Standings
