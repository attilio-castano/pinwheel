import Pinwheel.Collective.StandingsEstimate

/-! A complete test suite for a single fixed round budget. -/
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

def sameAt (g : Group ι) (c a b : Field ι) (us : List (Field ι)) (i : ι) (k : Nat) :=
  ∀ rs, rs.length = k → Aligned us.length (label us) rs →
    record g (tape c a rs) i = record g (tape c b rs) i

def trial (us : List (Field ι)) (k n : Nat) :=
  List.replicate k (planFor us (us.length-n))

def brief (g : Group ι) (c a : Field ι) (us : List (Field ι)) (i : ι) (k : Nat) :=
  history (provisional (listOf g c a us) (label us i) k) (label us i)

theorem briefLength (hi : Member g c i) (u : a i = true) :
    (brief g c a us i k).length = min (place g c a us i) (k+1) := by
  have m := activeKey (us:=us) hi u
  have ord : (listOf g c a us).Pairwise (· > ·) := (loaded (label_fit _)).order
  rw [brief,pathLength self,lastOne ord m,provisionalSize m,place]

theorem briefTake (hi : Member g c i) (u : a i = true) :
    (brief g c a us i k).take k = (history (listOf g c a us) (label us i)).take k := by
  have m := activeKey (us:=us) hi u
  have ord : (listOf g c a us).Pairwise (· > ·) := (loaded (label_fit _)).order
  rw [brief,history,history,lastOne ord m,List.take_length,←List.map_take,clip m,List.map_take]

theorem zipTrim {ls : List (List Bool)} {ts : List (Nat → Bool)} (h : ls.length = k) :
    ls.zipWith amount ts = ls.zipWith amount (ts.take k) := by
  rw [←trimPair,List.take_of_length_le (by omega)]

theorem shortDetector (hi : Member g c i) (u : a i = true)
    (e : Aligned us.length (label us) rs) :
    dLeft g (tape c a rs) i =
      1 + (((brief g c a us i rs.length).take rs.length).map
        (amount (List.replicate us.length true))).sum := by
  rw [detectors (label_fit us) hi u e,tiedVisits,briefTake hi u]
  rfl

theorem shortFee (hi : Member g c i) (u : a i = true)
    (e : Aligned us.length (label us) rs) :
    let w := tape c a rs
    let v := brief g c a us i rs.length
    rLeft g w i + dLeft g w i + (decide (v.length ≤ rs.length)).toNat =
      w.length + ((questionsAt i rs).zipWith amount (v.take rs.length)).sum := by
  dsimp only
  have l : decide (min (place g c a us i) (rs.length+1) ≤ rs.length) =
      decide (place g c a us i ≤ rs.length) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  rw [briefLength hi u,l,place,listOf,fees (label_fit us) hi u e,tiedFees]
  rw [zipTrim (k:=rs.length) (ls:=questionsAt i rs) (by simp [questionsAt]),briefTake hi u]
  rfl

theorem compareAny (hi : Member g c i) (u : a i = true) (v : b i = true)
    (same : ∀ n ≤ us.length, prior g c a us i k n = prior g c b us i k n) :
    sameAt g c a b us i k := by
  have m := activeKey (us:=us) hi u
  have p := activeKey (us:=us) hi v
  have h : brief g c a us i k = brief g c b us i k :=
    sameHistory (sortedPrefix (loaded (label_fit us)).order m)
      (sortedPrefix (loaded (label_fit us)).order p) self self (prefixFit bounded m)
      (prefixFit bounded p) same
  intro rs y e
  subst k
  have d : dLeft g (tape c a rs) i = dLeft g (tape c b rs) i := by
    rw [shortDetector hi u e,shortDetector hi v e,h]
  have s := shortFee hi u e
  have t := shortFee hi v e
  dsimp only at s t
  have len : (tape c a rs).length = (tape c b rs).length := rfl
  rw [h,d,len] at s
  simp only [record,d,Prod.mk.injEq]
  exact ⟨by omega,trivial⟩

theorem horizon (hi : Member g c i) (u : a i = true) (v : b i = true) :
    sameAt g c a b us i k ↔
      ∀ n ≤ us.length, prior g c a us i k n = prior g c b us i k n := by
  refine ⟨?_,compareAny hi u v⟩
  intro h n le
  have x := probe (us:=us) (k:=k) hi u le
  have y := probe (us:=us) (k:=k) hi v le
  let rs := trial us k n
  have e : Aligned us.length (label us) rs := by
    intro xs z
    simp [rs,trial] at z
    rw [z.2]
    exact planShape
  have m := h rs (by simp [rs,trial]) e
  have len : (tape c a rs).length = (tape c b rs).length := rfl
  simp only [record,Prod.mk.injEq] at m
  unfold rs trial at m len
  dsimp only at x y
  rw [len,m.1,m.2] at x
  exact x.symm.trans y

end Pinwheel.Collective.Standings
