import Pinwheel.Collective.StandingsWeight

/-! Across the retirement slot the number of unspent detector credits equals the number of live comparisons. -/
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

def visits (d x y : Nat) := weight (near x y) (List.replicate d true)

def earned (g : Group ι) (s : States ι) (w : List (Action ι)) (i : ι) :=
  w.length - (play g s w).detectorHits i

theorem double (hi : Member g c i) (l : Live s i) (b : Boundary g c s) :
    (play g s (roundSlots c xs)).detectorHits i +
      count true g s (scan c xs) i = (roundSlots c xs).length := by
  have h := telescope g s (scan c xs) i
  have z : (off (s i)).toNat = 0 := by rw [show s i = .live from l]; rfl
  have a : (off ((result g c s xs).finish i)).toNat + (off (out g c s xs i)).toNat = 1 := by
    have f := tied (xs:=xs) hi (s:=s)
    have e := nextRound (xs:=xs) b hi
    have k : ∀ q : States ι, off (q i) = false ↔ Live q i := by simp [off,Live]
    have u := k (result g c s xs).finish
    have v := k (out g c s xs)
    cases x : off ((result g c s xs).finish i) <;> cases y : off (out g c s xs i) <;> grind
  simp only [roundSlots,Duplex.concat,Duplex.chain,plus,play,payD,List.length_append,
    List.length_singleton,count,ite_true,Nat.add_zero]
  unfold out result at a
  dsimp only at h
  omega

theorem valueAt (hi : Member g c i) (l : Live s i) (b : Boundary g c s) :
    earned g s (roundSlots c xs) i = visits xs.length (score xs i) (best g c s xs) := by
  have a := double (xs:=xs) hi l b
  rw [measured hi l,flagLive] at a
  unfold earned visits
  omega

theorem bothSides : earned g s (body c (xs::rs)) i =
    earned g s (roundSlots c xs) i + earned g (out g c s xs) (body c rs) i := by
  have a := (Duplex.price g s (roundSlots c xs) i).2
  have b := (Duplex.price g (out g c s xs) (body c rs) i).2
  have e : body c (xs::rs) = roundSlots c xs ++ body c rs := List.flatMap_cons
  simp only [earned,e,List.length_append,Duplex.concat,Duplex.chain,plus,playRound.1]
  omega

theorem Table.detector (r : Table g c s f zs) (hi : Member g c i) (l : Live s i)
    (e : Aligned d f rs) :
    earned g s (body c rs) i = (((zs.take (rank zs (f i))).take rs.length).map (visits d (f i))).sum := by
  induction rs generalizing s zs
  · simp [earned,body,play]
  rename_i xs rs ih
  cases zs
  · exact False.elim (r.absent ⟨i,hi,l⟩)
  rename_i n zs
  obtain ⟨y,q⟩ := e.cons
  rw [bothSides,valueAt hi l r.clean,y.1,y.2,r.max y]
  by_cases v : f i = n
  · have early := retired r hi y v
    obtain ⟨_,_,h,_⟩ := inactive (g:=g) (rs:=rs) (c:=c) _ early
    simp [v,rank,earned,h]
  · rw [ih (zs:=zs) (r.shift y) (competes r hi l y v) q,
      succRank v,List.take_succ_cons,List.length_cons,List.take_succ_cons,List.map_cons,List.sum_cons]

theorem detectors (fit : ∀ i, f i < 2^d) (hi : Member g c i) (yes : a i = true)
    (e : Aligned d f rs) :
    let zs := roster g c a d f
    dLeft g (tape c a rs) i = 1 + (((zs.take (rank zs (f i))).take rs.length).map (visits d (f i))).sum := by
  dsimp only
  rw [←(loaded fit).detector hi ((entered hi).mpr yes) e]
  have b := (Duplex.price g (enter g c a) (body c rs) i).2
  have l : (off (next g (load c a) initial i)).toNat = 0 := by rw [start hi,yes]; rfl
  unfold enter at b
  simp only [earned,enter,dLeft,tape,play,List.length_cons,payD,l]
  omega

end Pinwheel.Collective.Standings
