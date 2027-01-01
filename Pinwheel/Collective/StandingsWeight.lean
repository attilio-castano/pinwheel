import Pinwheel.Collective.StandingsRegion

/-! Observe an arbitrary selection of the prefixes at which one member is still live. -/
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

def weight (v : Nat → Nat) : List Bool → Nat
  | [] => 0
  | b::bs => (if b then v (bs.length+1) else 0) + weight v bs

def flags (allLive : Bool) (i : ι) (xs : List (Column ι)) :=
  xs.map fun p => allLive || (p.mark i && !p.high i)

/-- Count all live entries or just voluntary silences. -/
def count (allLive : Bool) (g : Group ι) (s : States ι) (w : List (Action ι)) (i : ι) :=
  cost g s w i + if allLive then (play g s w).relayHits i else 0

def near (x y r : Nat) := (agree x y r).toNat

variable {allLive : Bool} {bs cs : List Bool} {v1 : Nat → Nat}

theorem length_flags : (flags allLive i xs).length = xs.length := by
  simp [flags]

theorem flagLive : flags true i xs = List.replicate xs.length true := by
  induction xs
  · rfl
  · rename_i p xs ih
    change true :: flags true i xs = _
    rw [ih,List.length_cons,List.replicate_succ]

theorem plusCount : count allLive g s (w++v) i =
    count allLive g s w i + count allLive g (play g s w).finish v i := by
  simp only [count,append,Duplex.concat,Duplex.chain,plus]
  cases allLive <;> simp <;> omega

theorem single (hi : Member g c i) :
    count allLive g s [digit c p] i =
    if allLive || (p.mark i && !p.high i) then (!off (s i)).toNat else 0 := by
  cases allLive
  · by_cases h : Live s i
    · simp only [count,cost,tick hi h]
      simp [show s i = .live from h,off,Bool.toNat]
    · have m : off (s i) = true := by simpa [off,Live] using h
      simp [count,cost,quietAt,m]
  · have e := one (digit c p) s i
    simp [count,cost,play,payR]
    cases l : off (s i) <;> simp [l] at e ⊢
    · rw [Nat.add_comm,e]
    · exact e.symm

theorem seen (hi : Member g c i) (l : Live s i) :
    (!off ((result g c s xs).finish i)).toNat =
      near (score (xs++ys) i) (best g c s (xs++ys)) ys.length := by
  have z := compared (xs:=xs) (ys:=ys) hi l
  unfold near
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  simpa [Live,off] using z

theorem longer (hi : Member g c i) (l : Live s i) :
    count allLive g s (scan c (xs++ys)) i = count allLive g s (scan c xs) i +
      weight (near (score (xs++ys) i) (best g c s (xs++ys))) (flags allLive i ys) := by
  induction ys generalizing xs
  · simp [weight,flags]
  rename_i p ys ih
  have a := ih (xs:=xs++[p])
  have b : scan c (xs++[p]) = scan c xs ++ [digit c p] := by simp [scan]
  rw [List.append_assoc,List.singleton_append,b,plusCount,single hi,←result,
    seen (ys:=p::ys) hi l,List.length_cons,Nat.add_assoc] at a
  have e : flags allLive i (p::ys) =
      (allLive || (p.mark i && !p.high i)) :: flags allLive i ys := rfl
  rw [e,weight,length_flags]
  exact a

theorem measured (hi : Member g c i) (l : Live s i) :
    count allLive g s (scan c xs) i =
      weight (near (score xs i) (best g c s xs)) (flags allLive i xs) := by
  have a := longer (allLive:=allLive) (xs:=[]) (ys:=xs) hi l
  have z : count allLive g s (scan c []) i = 0 := by simp [count,scan,cost,play]
  simpa [z] using a

end Pinwheel.Collective.Standings
