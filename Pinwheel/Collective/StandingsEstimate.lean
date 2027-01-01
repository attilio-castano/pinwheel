import Pinwheel.Collective.StandingsProvisional

/-! Read the local rank among the observed winners and one's own key, even when the run stops early. -/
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

theorem credit (hi : Member g c i) (y : a i = true) :
    let w := tape c a (region us vs k)
    let zs := listOf g c a (us++vs)
    let x := label (us++vs) i
    let score := (zs.take (min (rank zs x) k)).countP fun m => agree x m vs.length
    rLeft g w i + dLeft g w i + (decide (rank zs x ≤ k)).toNat =
      w.length + (if hasZero vs i then score else 0) := by
  have e := fromBalances (label_fit (us++vs)) hi y (localRate (us:=us) (vs:=vs) (k:=k) hi)
  dsimp only [totalCost,rate] at e
  unfold rate at e
  rw [List.length_replicate,List.map_replicate,List.take_replicate,
    units (r:=fun m => hasZero vs i && agree (label (us++vs) i) m vs.length)] at e
  cases z : hasZero vs i <;> simpa [z,region,listOf] using e

theorem provisionalRank (hi : Member g c i) (y : a i = true) :
    let w := tape c a (region us vs k)
    localRank w.length (rLeft g w i) (dLeft g w i) =
      prior g c a (us++vs) i k vs.length := by
  dsimp only
  rw [localRank,if_neg (Nat.ne_of_gt (positive hi y))]
  have m := activeKey (us:=us++vs) hi y
  have ord : (listOf g c a (us++vs)).Pairwise (· > ·) := (loaded (label_fit _)).order
  have e := status (n:=vs.length) (k:=k) ord m
  have fee := credit (us:=us) (vs:=vs) (k:=k) hi y
  dsimp only at fee
  unfold prior
  have le : 1 ≤ estimate (listOf g c a (us++vs)) (label (us++vs) i) k vs.length :=
    (prefixBounds self).1
  cases z : hasZero vs i
  · have h : estimate (listOf g c a (us++vs)) (label (us++vs) i) k vs.length = 1 :=
      atCeiling (sortedPrefix ord m) self z
    simp [z] at fee
    omega
  · rw [if_pos z] at fee
    omega

theorem probe (hi : Member g c i) (u : a i = true) (q : n ≤ us.length) :
    let w := tape c a (List.replicate k (planFor us (us.length-n)))
    localRank w.length (rLeft g w i) (dLeft g w i) = prior g c a us i k n := by
  have e := provisionalRank (k:=k) (us:=us.take (us.length-n))
    (vs:=us.drop (us.length-n)) hi u
  simpa [region,planFor,show us.length-(us.length-n) = n by omega] using e

theorem atMost {b : Nat → Bool} (h : zs.Pairwise (· > ·)) (m : x ∈ zs)
    (lt : ∀ y, b y = true → x < y) :
    (zs.take (min k (zs.idxOf x))).countP b = (zs.take k).countP b := by
  induction zs generalizing k
  · simp at m
  rename_i y zs ih
  cases k
  · simp
  rename_i k
  obtain ⟨f,r⟩ := List.pairwise_cons.mp h
  by_cases e : x = y
  · subst x
    have z : ((y::zs).take (k+1)).countP b = 0 := by
      apply List.countP_eq_zero.mpr
      intro n a p
      have u := lt n p
      rcases List.mem_cons.mp (List.mem_of_mem_take a) with v|v
      · omega
      · exact Nat.lt_asymm u (f n v)
    rw [z]; simp
  · have a := (List.mem_cons.mp m).resolve_left e
    rw [List.idxOf_cons,show (y == x) = false by simp [Ne.symm e]]
    simp only [cond_false,Nat.succ_min_succ,List.take_succ_cons,List.countP_cons]
    rw [ih r a]

theorem law (h : zs.Pairwise (· > ·)) (m : x ∈ zs) :
    estimate zs x k n =
      (zs.take k).countP (fun y => decide (x < y) && agree x y n) + 1 := by
  rw [estimate,nearer (sortedPrefix h m) self,provisional,List.countP_append]
  rw [atMost h m (by simp; grind)]
  simp

end Pinwheel.Collective.Standings
