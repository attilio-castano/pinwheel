import Pinwheel.Collective.AssignmentPlan

/-! The requestor can decode optimum shortage and excess from two dates and the sum of the plan. -/
namespace Pinwheel.Collective.Assignment

open Standings (Field Member Column Live digit retire load enter)
open Duplex (Action Pair States Phase Offer vote next offers off play initial full)
open Inhibit (Group)

variable {ι : Type} {g : Group ι} {c o a h : Field ι} {i j : ι} {s t : States ι}
  {p : Column ι} {d k n m x y : Nat}
variable {q : Pulse ι} {e : Event ι} {es fs : List (Event ι)}
variable {ps : List (Pulse ι)} {rs : List (List (Pulse ι))}
variable {f : ι → Nat} {zs ys xs : List Nat}
variable {b : ι → Nat} {plans : List (ι → Nat)} {us : List (Field ι)}
  {cs : List (Column ι)}

def shortfall (n r u : Nat) := u - (n-r)
def excess (n r totalRequested : Nat) := totalRequested + 1 - (n-r)

structure Solves (d k : Nat) (zs ys : List Nat) (n r u : Nat) : Prop where
  placed : shortfall n r u = penalty (supplyList d k zs) ys
  extra : excess n r ys.sum = penalty ys (supplyList d k zs)
  cuts : shortfall n r u = total (need (supplyList d k zs) ys) (d+1)
  selection : ∀ us vs rest, (pool d k zs).Perm (us++rest) → ys.Perm vs →
    us.length = vs.length → shortfall n r u ≤ penalty us vs
  best : ∀ us vs, (supplyList d k zs).Perm us → ys.Perm vs →
    shortfall n r u + excess n r ys.sum ≤ distance us vs

theorem solve (z : Roles g c o) (hi : Member g o i) (p : Plan us.length (demand plans i)) :
    let w := tape c o a (script us plans)
    let zs := Standings.listOf g c a us
    Solves us.length plans.length zs (demand plans i) w.length
      (Standings.rLeft g w i) (Standings.dLeft g w i) := by
  let zs := Standings.listOf g c a us
  let xs := supplyList us.length plans.length zs
  let ys := demand plans i
  let w := tape c o a (script us plans)
  change Solves us.length plans.length zs ys w.length (Standings.rLeft g w i) (Standings.dLeft g w i)
  have len : ys.length = plans.length := by simp [ys,demand]
  have order : zs.Pairwise (· > ·) := (Standings.loaded (Standings.label_fit us)).order
  have ord : Ordered xs := (sortedPool order).take
  have width : xs.length = ys.length := available.trans len.symm
  have sx : ∀ x ∈ xs, x ≤ us.length + 1 := fun x h => bounds x (List.mem_of_mem_take h)
  have sy : ∀ y ∈ ys, y ≤ us.length + 1 := fun y h => Nat.le_succ_of_le (p.2 y h).2
  have r : w.length - Standings.rLeft g w i = 1 + shared xs ys := (balances z hi p).1
  have t : Standings.dLeft g w i = 1 + xs.sum := (balances z hi p).2
  obtain ⟨l,b,_⟩ := identities width
  have sl : shortfall w.length (Standings.rLeft g w i) (Standings.dLeft g w i) = penalty xs ys := by
    unfold shortfall
    omega
  have se : excess w.length (Standings.rLeft g w i) ys.sum = penalty ys xs := by
    unfold excess
    omega
  refine ⟨sl,se,sl.trans (optimalCuts ord p.1 width sx),?_,?_⟩
  · intro u v rest select perm eq
    have s := selectBest (sortedPool order) p.1 bounds select perm eq
    rw [len] at s
    rw [sl]
    exact s
  · intro u v ex ey
    rw [sl,se]
    exact (optimal ord p.1 width sx sy ex ey).2.2

end Pinwheel.Collective.Assignment
