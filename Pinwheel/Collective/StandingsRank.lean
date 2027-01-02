import Pinwheel.Collective.StandingsAccount

/-! Private dense rank after a bounded number of rounds. The answer requires two local dates and the program length. -/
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

def listOf (g : Group ι) (c a : Field ι) (us : List (Field ι)) :=
  roster g c a us.length (label us)

def place (g : Group ι) (c a : Field ι) (us : List (Field ι)) (i : ι) :=
  rank (listOf g c a us) (label us i)

def ask (us hs : List (Field ι)) := hs.map fun h => mark h us

def dense (us : List (Field ι)) (k : Nat) := ask us (List.replicate k always)

/-- Return zero for an absent member. Return k+1 when present but still waiting. -/
def localRank (n r d : Nat) := if d = 0 then 0 else max 1 (r+d+1-n)

variable {hs : List (Field ι)}

theorem activeKey (hi : Member g c i) (yes : a i = true) :
    label us i ∈ listOf g c a us := by
  exact (roster_mem (label_fit us)).mpr ⟨i,hi,yes,rfl⟩

theorem counts (hi : Member g c i) (yes : a i = true) :
    place g c a us i = (listOf g c a us).countP (fun n => label us i < n) + 1 := by
  exact rank_count (loaded (label_fit us)).order (activeKey hi yes)

theorem topPlace (hi : Member g c i) (yes : a i = true) (kingKey : hasZero us i = false) :
    place g c a us i = 1 := by
  have l := (entered hi).mpr yes
  have e := king (h:=always) hi l kingKey
  have x := ((tied hi).mp e).2
  rw [valid.2] at x
  have r : Table g c (enter g c a) (label us) (listOf g c a us) := loaded (label_fit us)
  unfold place
  cases h : listOf g c a us
  · rfl
  rename_i n zs
  rw [h] at r
  rw [r.max valid] at x
  simp [rank,x]

theorem sumLeft {u : β → Bool} (le : ls.length ≤ zs.length) :
    (ls.zipWith (fun a _ => (u a).toNat) zs).sum = ls.countP u := by
  induction ls generalizing zs
  · simp
  rename_i l ls ih
  cases zs
  · simp at le
  rename_i n zs
  simp at le
  rw [List.zipWith_cons_cons,List.sum_cons,ih le,List.countP_cons]
  cases u l <;> simp <;> omega

theorem questions (hi : Member g c i) : Tariff g c i us.length (label us)
    (fun h => mark h us) (fun h _ => (h i && hasZero us i).toNat) hs := by
  exact ⟨fun _ _ => valid,fun _ _ _ l => bill hi l⟩

theorem answer (hi : Member g c i) (yes : a i = true) :
    let w := tape c a (ask us hs)
    let m := place g c a us i
    rLeft g w i + dLeft g w i + (decide (m ≤ hs.length)).toNat =
      w.length + (hs.take m).countP (fun h => h i && hasZero us i) := by
  have le : place g c a us i ≤ (listOf g c a us).length :=
    List.idxOf_lt_length_iff.mpr (activeKey hi yes)
  have e := fromBalances (label_fit us) hi yes (questions (us:=us) (hs:=hs) hi)
  have t := sumLeft (u:=fun h : Field ι => h i && hasZero us i)
    (Nat.le_trans (List.length_take_le _ hs) le)
  dsimp only [totalCost] at e
  dsimp only
  rw [←t]
  exact e

theorem privateRank (hi : Member g c i) :
    let w := tape c a (dense us k)
    localRank w.length (rLeft g w i) (dLeft g w i) =
      if a i then min (place g c a us i) (k+1) else 0 := by
  dsimp only
  unfold localRank dense
  cases y : a i
  · rw [(inactiveDates hi y).1]
    simp
  have pos := positive (rs:=ask us (List.replicate k always)) hi y
  rw [if_neg (Nat.ne_of_gt pos)]
  have t := answer (hs:=List.replicate k always) (us:=us) hi y
  dsimp only at t
  rw [List.length_replicate,List.take_replicate,List.countP_replicate] at t
  have x : 0 < place g c a us i := Nat.succ_pos _
  simp only [always,Bool.true_and,Bool.toNat] at t
  cases h : hasZero us i
  · have one := topPlace hi y h
    simp [h,one] at t ⊢
    by_cases b : 1 ≤ k <;> simp [b] at t <;> omega
  · by_cases b : place g c a us i ≤ k <;> simp [b,h] at t ⊢ <;> omega

end Pinwheel.Collective.Standings
