import Pinwheel.Collective.StandingsPrefix

/-! Count only higher or equal keys that agree on a prefix. No member needs a list of those keys. -/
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

def prefixRank (zs : List Nat) (x n : Nat) :=
  (zs.take (rank zs x)).countP fun y => agree x y n

def within (g : Group ι) (c a : Field ι) (us : List (Field ι)) (i : ι) (n : Nat) :=
  prefixRank (listOf g c a us) (label us i) n

def district (us vs : List (Field ι)) :=
  mark never us ++ mark always vs

def rate (x n : Nat) (pay : Bool) (_ : Unit) (y : Nat) :=
  (pay && agree x y n).toNat

theorem localShape : Same (us++vs).length (label (us++vs)) (district us vs) := by
  constructor
  · simp only [district,List.length_append,valid.1]
  · intro i
    have e : bits (district us vs) i = (us++vs).map (fun b => b i) := by
      rw [district,bits,List.map_append,←bits,←bits,raw,raw,List.map_append]
    exact congrArg Radix.value e

theorem prices (hi : Member g c i) (l : Live s i) :
    cost g s (scan c (district us vs)) i =
      rate (label (us++vs) i) vs.length (hasZero vs i) () (best g c s (district us vs)) := by
  have cmp := compared (xs:=mark never us) (ys:=mark always vs) hi l
  rw [←district,localShape.2,valid.1] at cmp
  have e : scan c (district us vs) = scan c (mark never us) ++ scan c (mark always vs) :=
    List.map_append
  rw [e,append,bill hi l]
  by_cases a : Live (result g c s (mark never us)).finish i
  · rw [←result,bill hi a]
    simp [rate,always,never,cmp.mp a]
  · rw [←result,muted hi a]
    simp [rate,never,mt cmp.mpr a]

theorem localRate (hi : Member g c i) :
    Tariff g c i (us++vs).length (label (us++vs))
      (fun _ : Unit => district us vs) (rate (label (us++vs) i) vs.length (hasZero vs i))
      (List.replicate k ()) := by
  exact ⟨fun _ _ => localShape,fun _ _ _ l => prices hi l⟩

theorem grade (h : zs.Pairwise (· > ·)) (mem : x ∈ zs) :
    ∀ y ∈ zs.take (rank zs x), x ≤ y := by
  induction zs
  · simp at mem
  rename_i n zs ih
  obtain ⟨lt,t⟩ := List.pairwise_cons.mp h
  by_cases e : x = n
  · simp [e,rank]
  · have m := (List.mem_cons.mp mem).resolve_left e
    rw [succRank e,List.take_succ_cons]
    intro y a
    rcases List.mem_cons.mp a with b|b
    · exact b ▸ Nat.le_of_lt (lt x m)
    · exact ih t m y b

theorem prefixBounds (mem : x ∈ zs) : 1 ≤ prefixRank zs x n ∧ prefixRank zs x n ≤ rank zs x := by
  unfold prefixRank
  have a := List.idxOf_lt_length_iff.mpr mem
  have u : zs.take (rank zs x) = zs.take (zs.idxOf x) ++ [x] := by
    rw [rank,List.take_succ_eq_append_getElem a,List.getElem_idxOf]
  constructor
  · rw [u,List.countP_append]
    simp [agree]
  · exact Nat.le_trans List.countP_le_length (List.length_take_le _ _)

theorem atCeiling (h : zs.Pairwise (· > ·)) (m : label (us++vs) i ∈ zs)
    (z : hasZero vs i = false) : prefixRank zs (label (us++vs) i) vs.length = 1 := by
  let x := label (us++vs) i
  have a := List.idxOf_lt_length_iff.mpr m
  unfold prefixRank rank
  rw [List.take_succ_eq_append_getElem a,List.getElem_idxOf,List.countP_append]
  have e : (zs.take (zs.idxOf x)).countP (fun y => agree x y vs.length) = 0 := by
    apply List.countP_eq_zero.mpr
    intro y v p
    obtain ⟨j,le,rfl⟩ := List.mem_take_iff_getElem.mp v
    have lt := List.pairwise_iff_getElem.mp h j (zs.idxOf x) (by omega) a (by omega)
    rw [List.getElem_idxOf] at lt
    exact (Nat.ne_of_lt lt) (ceiling z (Nat.le_of_lt lt) p).symm
  rw [e]
  simp [agree]

end Pinwheel.Collective.Standings
