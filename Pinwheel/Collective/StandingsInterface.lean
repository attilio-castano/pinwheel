import Pinwheel.Collective.StandingsHistory

/-! The list of shared prefixes with the successive winners determines even the individual dates. -/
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

def amount (bs : List Bool) (h : Nat → Bool) :=
  weight (fun j => (h j).toNat) bs

def indistinct (g : Group ι) (c a b : Field ι) (us : List (Field ι)) (i : ι) :=
  ∀ rs, Aligned us.length (label us) rs →
    record g (tape c a rs) i = record g (tape c b rs) i

theorem trimPair {γ δ ε : Type} {f : γ → δ → ε} {a : List γ} {b : List δ} :
    (a.take k).zipWith f b = a.zipWith f (b.take k) := by
  induction k generalizing a b
  · simp
  · cases a <;> cases b <;> simp [ *]

theorem tiedFees {ls : List (List Bool)} :
    totalCost (rates x) ls zs x =
      (ls.zipWith amount (history zs x)).sum := by
  rw [totalCost,trimPair,history,List.zipWith_map_right]
  rfl

theorem tiedVisits :
    (((zs.take (rank zs x)).take k).map (visits d x)).sum =
      (((history zs x).take k).map (amount (List.replicate d true))).sum := by
  rw [history,←List.map_take,List.map_map]
  rfl

theorem bounded : ∀ y ∈ listOf g c a us, y < 2^us.length := by
  intro y h
  exact List.mem_range.mp (List.mem_reverse.mp (List.mem_filter.mp h).1)

theorem determine (hi : Member g c i) (u : a i = true) (v : b i = true)
    (same : history (listOf g c a us) (label us i) = history (listOf g c b us) (label us i)) :
    indistinct g c a b us i := by
  intro rs e
  have rankEq := congrArg List.length same
  rw [pathLength (activeKey hi u),pathLength (activeKey hi v)] at rankEq
  have d : dLeft g (tape c a rs) i = dLeft g (tape c b rs) i := by
    rw [detectors (label_fit us) hi u e,detectors (label_fit us) hi v e,tiedVisits,tiedVisits]
    unfold listOf at same
    rw [same]
  have s := fees (label_fit us) hi u e
  have t := fees (label_fit us) hi v e
  dsimp only at s t
  unfold listOf at same rankEq
  have len : (tape c a rs).length = (tape c b rs).length := rfl
  rw [tiedFees,rankEq,same,d,len] at s
  rw [tiedFees] at t
  simp only [record,d,Prod.mk.injEq]
  exact ⟨by omega,trivial⟩

theorem sameTests (hi : Member g c i) (u : a i = true) (v : b i = true)
    (same : ∀ n ≤ us.length, within g c a us i n = within g c b us i n) :
    indistinct g c a b us i := by
  apply determine hi u v
  exact sameHistory (loaded (label_fit us)).order (loaded (label_fit us)).order
    (activeKey hi u) (activeKey hi v) bounded bounded same

theorem compareRegion (hi : Member g c i) (u : a i = true) (v : b i = true)
    (e : indistinct g c a b us i) (h : n ≤ us.length) :
    within g c a us i n = within g c b us i n := by
  let cut : ι → Nat := fun _ => us.length - n
  let k := max (place g c a us i) (place g c b us i)
  have x := separate (cut:=cut) (us:=us) (k:=k) hi u (Nat.le_max_left _ _)
  have y := separate (cut:=cut) (us:=us) (k:=k) hi v (Nat.le_max_right _ _)
  have m := e (manyRegions us cut k) legal
  have len : (tape c a (manyRegions us cut k)).length = (tape c b (manyRegions us cut k)).length := rfl
  have j : us.length - cut i = n := by unfold cut; omega
  simp only [record,Prod.mk.injEq] at m
  dsimp only at x y
  rw [j,len,m.1,m.2] at x
  rw [j] at y
  exact x.symm.trans y

theorem classify (hi : Member g c i) (u : a i = true) (v : b i = true) :
    indistinct g c a b us i ↔
      ∀ n ≤ us.length, within g c a us i n = within g c b us i n := by
  exact ⟨fun e _ h => compareRegion hi u v e h,sameTests hi u v⟩

end Pinwheel.Collective.Standings
