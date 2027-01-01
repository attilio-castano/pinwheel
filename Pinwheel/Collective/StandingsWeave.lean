import Pinwheel.Collective.StandingsProjection

/-! A port may select any aligned template, separately in each round. Combine only its own marks. -/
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

abbrev Row (ι : Type) := ι → List (Column ι)

def weave (us : List (Field ι)) (row : Row ι) :=
  List.ofFn fun j : Fin us.length =>
    Column.mk us[j] (fun i => ((row i)[j.val]?.getD ⟨never,never⟩).mark i)

def overlay (us : List (Field ι)) (rows : List (Row ι)) := rows.map (weave us)

def alone (rows : List (Row ι)) (i : ι) := rows.map fun row => row i

def planFor (us : List (Field ι)) (n : Nat) :=
  district (us.take n) (us.drop n)

def manyRegions (us : List (Field ι)) (cut : ι → Nat) (k : Nat) :=
  overlay us (List.replicate k (fun i => planFor us (cut i)))

variable {cut : ι → Nat} {row : Row ι} {rows : List (Row ι)}

theorem woven : Same us.length (label us) (weave us row) := by
  refine ⟨by simp [weave],?_⟩
  intro i
  unfold score bits label weave
  apply congrArg Radix.value
  apply List.ext_getElem (by simp)
  intro j h l
  simp

theorem identical (a : Same d f xs) (b : Same d f ys) :
    bits xs i = bits ys i := by
  apply (Radix.exact_bits (by simp [bits,a.1,b.1])).mp
  exact (a.2 i).trans (b.2 i).symm

theorem wovenFlags (a : Same us.length (label us) (row i)) :
    flags false i (weave us row) = flags false i (row i) := by
  have b := identical (i:=i) (xs:=weave us row) woven a
  apply List.ext_getElem (by simp [length_flags,woven.1,a.1])
  intro j h l
  have lt : j < (row i).length := by simpa [length_flags] using l
  have z := congrArg (fun xs : List Bool => xs[j]?) b
  have ll : j < us.length := a.1 ▸ lt
  simp [bits,weave] at z
  simp [ll,List.getElem?_eq_getElem lt] at z
  simp [flags,weave,List.getElem?_eq_getElem lt,z]

theorem legal : Aligned us.length (label us) (overlay us rows) := by
  intro xs hx
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  exact woven

theorem projection (a : Aligned us.length (label us) (alone rows i)) :
    questionsAt i (overlay us rows) = questionsAt i (alone rows i) := by
  simp only [questionsAt,overlay,alone,List.map_map]
  apply List.map_congr_left
  intro row h
  exact wovenFlags (a _ (List.mem_map.mpr ⟨row,h,rfl⟩))

theorem independent (hi : Member g c i)
    (e : Aligned us.length (label us) (alone rows i)) :
    let w := tape c a (overlay us rows)
    let v := tape c a (alone rows i)
    w.length = v.length ∧ record g w i = record g v i := by
  dsimp only
  have len : (tape c a (overlay us rows)).length = (tape c a (alone rows i)).length := by
    simp only [tape,List.length_cons,lengths legal,lengths e]
    simp [overlay,alone]
  refine ⟨len,?_⟩
  cases y : a i
  · simp [record,(inactiveDates hi y).1,(inactiveDates hi y).2,len]
  · exact sameRanks (label_fit us) hi y legal e (projection e)

theorem planShape : Same us.length (label us) (planFor us n) := by
  simpa [planFor] using localShape (us:=us.take n) (vs:=us.drop n)

theorem separate (hi : Member g c i) (yes : a i = true) (win : place g c a us i ≤ k) :
    let w := tape c a (manyRegions us cut k)
    localRank w.length (rLeft g w i) (dLeft g w i) =
      within g c a us i (us.length-cut i) := by
  let rows := List.replicate k (fun i => planFor us (cut i))
  have e : Aligned us.length (label us) (alone rows i) := by
    intro xs h
    simp [alone,rows] at h
    rw [h.2]
    exact planShape
  obtain ⟨len,r⟩ := independent (a:=a) hi e
  have t := localResult (us:=us.take (cut i)) (vs:=us.drop (cut i)) (k:=k) hi yes (by simpa using win)
  change localRank (tape c a (overlay us rows)).length (record g (tape c a (overlay us rows)) i).1
    (record g (tape c a (overlay us rows)) i).2 = _
  rw [len,r]
  simpa [alone,record,rows,region,planFor] using t

end Pinwheel.Collective.Standings
