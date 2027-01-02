import Pinwheel.Collective.StandingsBoard

/-! Greater keys that share a prefix form a suffix of the winning rounds through retirement. -/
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

def path (x y : Nat) := fun n => agree x y n

def history (zs : List Nat) (x : Nat) := (zs.take (rank zs x)).map (path x)

def Suffix (bs : List Bool) := bs.Pairwise (fun b c => b = true → c = true)

variable {ts : List Nat}

theorem Suffix.copies {b : Bool} (s : Suffix (b::bs)) (y : b = true) :
    bs.countP id = bs.length := by
  exact List.countP_eq_length.mpr (fun a h => (List.pairwise_cons.mp s).1 a h y)

theorem Suffix.unique (s : Suffix bs) (t : Suffix cs)
    (len : bs.length = cs.length) (cnt : bs.countP id = cs.countP id) : bs = cs := by
  induction bs generalizing cs
  · simpa using len.symm
  rename_i b bs ih
  cases cs
  · simp at len
  rename_i c cs
  have p := s.copies
  have q := t.copies
  have u := List.countP_le_length (l:=bs) (p:=id)
  have v := List.countP_le_length (l:=cs) (p:=id)
  rw [List.countP_cons,List.countP_cons] at cnt
  simp only [List.length_cons,Nat.succ.injEq] at len
  have bc : b = c := by
    cases b <;> cases c <;> simp only [id_eq, Bool.false_eq_true, ↓reduceIte, true_implies] at p q cnt ⊢
    all_goals omega
  have e := ih (List.pairwise_cons.mp s).2 (List.pairwise_cons.mp t).2 len
    (by rw [bc] at cnt; omega)
  rw [e,bc]

theorem Suffix.prefixes (ord : zs.Pairwise (· > ·)) (mem : x ∈ zs) :
    Suffix ((history zs x).map (fun f => f n)) := by
  rw [history,List.map_map]
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ ord.take
  intro a b _ low lt eq
  change agree x a n = true at eq
  change agree x b n = true
  simp only [agree,beq_iff_eq] at eq ⊢
  have l := Nat.div_le_div_right (c:=2^n) (grade ord mem b low)
  have u := Nat.div_le_div_right (c:=2^n) (Nat.le_of_lt lt)
  omega

theorem pathLength (mem : x ∈ zs) : (history zs x).length = rank zs x := by
  rw [history,List.length_map]
  exact List.length_take_of_le (List.idxOf_lt_length_iff.mpr mem)

theorem pathCount : ((history zs x).map fun f => f n).countP id = prefixRank zs x n := by
  rw [history,List.countP_map,List.countP_map]
  rfl

theorem rootRank (mem : x ∈ zs) (fit : ∀ y ∈ zs, y < 2^d) (h : d ≤ n) :
    prefixRank zs x n = rank zs x := by
  have same : rank zs x ≤ zs.length := List.idxOf_lt_length_iff.mpr mem
  exact (List.countP_eq_length.mpr
    (fun y z => wide (fit x mem) (fit y (List.mem_of_mem_take z)) h)).trans
    (List.length_take_of_le same)

theorem sameHistory (u : zs.Pairwise (· > ·)) (v : ts.Pairwise (· > ·))
    (p : x ∈ zs) (q : x ∈ ts) (fit : ∀ y ∈ zs, y < 2^d) (fit' : ∀ y ∈ ts, y < 2^d)
    (same : ∀ n ≤ d, prefixRank zs x n = prefixRank ts x n) :
    history zs x = history ts x := by
  have r := same d (Nat.le_refl _)
  rw [rootRank p fit (Nat.le_refl _),rootRank q fit' (Nat.le_refl _)] at r
  have l : (history zs x).length = (history ts x).length := by rw [pathLength p,pathLength q,r]
  refine List.ext_getElem l ?_
  intro j a b
  funext n
  have s : prefixRank zs x n = prefixRank ts x n := by
    by_cases z : n ≤ d
    · exact same n z
    · rw [rootRank p fit (by omega),rootRank q fit' (by omega),r]
  have e := Suffix.unique (Suffix.prefixes (n:=n) u p) (Suffix.prefixes v q)
    (by simp [l]) (by rw [pathCount,pathCount,s])
  have g := congrArg (fun bs => bs[j]?) e
  simpa [List.getElem?_eq_getElem a,List.getElem?_eq_getElem b] using g

end Pinwheel.Collective.Standings
