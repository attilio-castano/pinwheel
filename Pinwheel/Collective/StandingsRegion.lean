import Pinwheel.Collective.StandingsCohort

/-! For any selected member the same arithmetic reads its dense rank in a specified region. -/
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

def region (us vs : List (Field ι)) (k : Nat) := List.replicate k (district us vs)

theorem units {r : Nat → Bool} :
    ((List.replicate k ()).zipWith (fun _ y => (r y).toNat) zs).sum = (zs.take k).countP r := by
  induction k generalizing zs
  · simp
  rename_i k ih
  cases zs
  · simp
  rename_i n zs
  rw [List.replicate_succ,List.zipWith_cons_cons,List.sum_cons,ih,List.take_succ_cons,List.countP_cons]
  cases r n <;> simp <;> omega

theorem rateTotal {pay : Bool} (le : rank zs x ≤ k) :
    totalCost (rate x n pay) (List.replicate k ()) zs x =
      if pay then prefixRank zs x n else 0 := by
  unfold totalCost rate
  rw [List.take_replicate,Nat.min_eq_left le,units (r:=fun y => pay && agree x y n)]
  cases pay <;> simp [prefixRank]

theorem regionCredit (hi : Member g c i) (yes : a i = true)
    (win : place g c a (us++vs) i ≤ k) :
    let w := tape c a (region us vs k)
    rLeft g w i + dLeft g w i + 1 =
      w.length + (if hasZero vs i then within g c a (us++vs) i vs.length else 0) := by
  have e := fromBalances (label_fit (us++vs)) hi yes (localRate (us:=us) (vs:=vs) (k:=k) hi)
  dsimp only at e
  unfold place listOf at win
  rw [List.length_replicate,decide_eq_true win,Bool.toNat_true,rateTotal win,List.map_replicate] at e
  exact e

theorem localResult (hi : Member g c i) (yes : a i = true)
    (win : place g c a (us++vs) i ≤ k) :
    let w := tape c a (region us vs k)
    localRank w.length (rLeft g w i) (dLeft g w i) =
      within g c a (us++vs) i vs.length := by
  dsimp only
  rw [localRank,if_neg (Nat.ne_of_gt (positive hi yes))]
  have fee := regionCredit hi yes win
  dsimp only at fee
  have mem := activeKey (us:=us++vs) hi yes
  have low : 1 ≤ within g c a (us++vs) i vs.length := (prefixBounds mem).1
  cases y : hasZero vs i
  · have top : within g c a (us++vs) i vs.length = 1 :=
      atCeiling (loaded (label_fit (us++vs))).order mem y
    simp [y] at fee
    omega
  · simp [y] at fee
    omega

theorem nearer (h : zs.Pairwise (· > ·)) (mem : x ∈ zs) :
    prefixRank zs x n = zs.countP (fun y => decide (x < y) && agree x y n) + 1 := by
  induction zs
  · simp at mem
  rename_i y zs ih
  obtain ⟨lt,t⟩ := List.pairwise_cons.mp h
  by_cases e : x = y
  · subst x
    have z : zs.countP (fun m => decide (y < m) && agree y m n) = 0 := by
      apply List.countP_eq_zero.mpr
      intro m a
      simp [Nat.not_lt.mpr (Nat.le_of_lt (lt m a))]
    simp [prefixRank,rank,z,show agree y y n = true by simp [agree]]
  · have m := (List.mem_cons.mp mem).resolve_left e
    have u := ih t m
    unfold prefixRank at u ⊢
    rw [succRank e,List.take_succ_cons,List.countP_cons,u,List.countP_cons]
    simp [show x < y from lt x m] <;> omega

end Pinwheel.Collective.Standings
