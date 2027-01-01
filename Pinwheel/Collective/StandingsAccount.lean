import Pinwheel.Collective.StandingsMark

/-! Compose private costs up to and including retirement. The schedule can change each round. -/
namespace Pinwheel.Collective.Standings

open Duplex (Action Pair States Phase Offer payD payR vote next play off offers initial full empty)
open Inhibit (Group Counter plus)

variable {ι : Type} {g : Group ι} {s : States ι} {u : Action ι} {w v : List (Action ι)}
  {i j : ι} {k n m t x y z : Nat}
variable {a b c h : Field ι} {p q : Column ι} {xs ys : List (Column ι)}
  {zs : List Nat}
variable {f : ι → Nat} {d : Nat} {rs : List (List (Column ι))}
variable {us vs : List (Field ι)}

def rank (zs : List Nat) (n : Nat) := zs.idxOf n + 1

variable {β : Type} {emit : β → List (Column ι)} {price : β → Nat → Nat} {ls : List β}

def totalCost (price : β → Nat → Nat) (ls : List β) (zs : List Nat) (n : Nat) :=
  ((ls.take (rank zs n)).zipWith price zs).sum

structure Tariff (g : Group ι) (c : Field ι) (i : ι) (d : Nat) (f : ι → Nat)
    (emit : β → List (Column ι)) (price : β → Nat → Nat) (ls : List β) : Prop where
  shape : ∀ l ∈ ls, Same d f (emit l)
  fee : ∀ l ∈ ls, ∀ s, Live s i →
    cost g s (scan c (emit l)) i = price l (best g c s (emit l))

theorem aligned (h : Tariff g c i d f emit price ls) : Aligned d f (ls.map emit) := by
  rintro xs hx
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
  exact h.shape l hl

theorem Tariff.tail {l : β} (h : Tariff g c i d f emit price (l::ls)) :
    Tariff g c i d f emit price ls := by
  exact ⟨fun _ a => h.shape _ (List.mem_cons_of_mem _ a),
    fun _ a => h.fee _ (List.mem_cons_of_mem _ a)⟩

theorem invoice (hi : Member g c i) :
    cost g s (body c (xs::rs)) i = cost g s (scan c xs) i + cost g (out g c s xs) (body c rs) i := by
  simp only [body,List.flatMap_cons,append,quietRound hi,playRound.1]

theorem retired (r : Table g c s f (n::zs)) (hi : Member g c i) (y : Same d f xs)
    (eq : f i = n) : Early (out g c s xs) i := by
  apply (boundary i hi).resolve_left
  rw [nextRound r.clean hi,y.2,eq,r.max y]
  simp

theorem competes (r : Table g c s f (n::zs)) (hi : Member g c i) (l : Live s i)
    (y : Same d f xs) (ne : f i ≠ n) : Live (out g c s xs) i := by
  rw [nextRound r.clean hi,y.2,r.max y]
  exact ⟨l,ne⟩

theorem succRank (ne : m ≠ n) : rank (n::zs) m = rank zs m + 1 := by
  simp [rank,List.idxOf_cons,show (n == m) = false by simp [Ne.symm ne]]

theorem Table.account (r : Table g c s f zs) (hi : Member g c i) (l : Live s i)
    (e : Tariff g c i d f emit price ls) :
    cost g s (body c (ls.map emit)) i = totalCost price ls zs (f i) ∧
    off ((future g c s (ls.map emit)).finish i) = decide (rank zs (f i) ≤ ls.length) := by
  induction ls generalizing s zs
  · simp [body,cost,totalCost,future,play,off,show s i = .live from l,rank]
  rename_i u ls ih
  cases zs
  · exact False.elim (r.absent ⟨i,hi,l⟩)
  rename_i n zs
  have y := e.shape u List.mem_cons_self
  rw [List.map_cons,invoice hi,forward,Duplex.chain,e.fee u List.mem_cons_self s l,r.max y]
  by_cases eq : f i = n
  · have early := retired r hi y eq
    obtain ⟨frozen,z,_⟩ := inactive (g:=g) (rs:=ls.map emit) (c:=c) _ early
    simp [totalCost,eq,rank,z,future,earlyOff frozen]
  · obtain ⟨a,b⟩ := ih (zs:=zs) (r.shift y) (competes r hi l y eq) e.tail
    rw [a,b]
    simp [totalCost,succRank eq]

theorem rank_count (h : zs.Pairwise (· > ·)) (mem : n ∈ zs) :
    rank zs n = zs.countP (fun m => n < m) + 1 := by
  induction zs
  · simp at mem
  rename_i m zs ih
  obtain ⟨lt,t⟩ := List.pairwise_cons.mp h
  by_cases a : n = m
  · subst n
    have e : zs.countP (fun x => m < x) = 0 := List.countP_eq_zero.mpr (by
      intro x b
      have := lt x b
      simp
      omega)
    simp [rank,e]
  · have mem' := (List.mem_cons.mp mem).resolve_left a
    rw [succRank a,ih t mem',List.countP_cons]
    simp [show n < m from lt n mem']

theorem fromBalances (fit : ∀ i, f i < 2^d) (hi : Member g c i) (l : a i = true)
    (e : Tariff g c i d f emit price ls) :
    let w := tape c a (ls.map emit)
    let zs := roster g c a d f
    rLeft g w i + dLeft g w i + (decide (rank zs (f i) ≤ ls.length)).toNat =
      w.length + totalCost price ls zs (f i) := by
  obtain ⟨p,q⟩ := (loaded fit).account hi ((entered hi).mpr l) e
  dsimp only
  rw [←q,←p,balance]

end Pinwheel.Collective.Standings
