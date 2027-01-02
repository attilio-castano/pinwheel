import Pinwheel.Collective.FlowReturnParallel

/-! Executable first contacts. A sentinel at the last date makes the search total. -/
namespace Pinwheel.Collective.Flow.Return

namespace Search
open Admit Line
variable {n i a b k : Nat} {e f : Graph} {x y : Request}

def first (n : Nat) (p : Nat → Bool) := (List.range (n+1)).findIdx p

theorem finds {p : Nat → Bool} (yes : p n = true) :
    first n p ≤ n ∧ Least (fun j => p j) (first n p) := by
  have h : first n p < (List.range (n+1)).length := List.findIdx_lt_length_of_exists
    ⟨n,List.mem_range.mpr (Nat.lt_succ_self _),yes⟩
  obtain ⟨good,before⟩ := (List.findIdx_eq (p:=p) h).mp rfl
  simp only [List.getElem_range] at good before
  refine ⟨by simpa [Nat.lt_succ_iff] using h,good,?_⟩
  intro i l
  simp [before i l]

def free (n : Nat) (e f : Graph) (x y : Request) (j : Nat) :=
  decide (j ∉ greedy e x n ∧ j ∉ greedy f y n)

def job (n : Nat) (e f : Graph) (x y : Request) :=
  first n (free n e f x y)

def crew (row : Nat) := first 3 (Six.names row)

def bookAt (rows : List Nat) (k : Nat) := crew (rows[k]?.getD 0)

def panelAt (accept : Nat) := (List.range 4).map (Nat.testBit accept)

theorem vacancy :
    job n e f x y ≤ n ∧ Least (Parallel.vacant n e f x y) (job n e f x y) := by
  have full (d : Graph) (u : Request) : n ∉ greedy d u n := fun m =>
    Nat.lt_irrefl _ ((maximal d u n n).mp m).1
  have s := finds (n:=n) (p:=free n e f x y) (by simp [free,full])
  have eq : (fun j => free n e f x y j = true) = Parallel.vacant n e f x y := by
    funext j
    simp [free,Parallel.vacant]
  rw [eq] at s
  exact s

theorem index : eligible Six.crews x i ↔ i < 4 ∧ x i = true := by
  constructor
  · rintro ⟨j,m,h,rfl⟩
    simp [Six.crews] at m
    rcases m with rfl|rfl|rfl|rfl <;> exact ⟨by decide,h⟩
  rintro ⟨l,h⟩
  have s : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases s with rfl|rfl|rfl|rfl <;> exact ⟨_,by decide,h,rfl⟩

variable {P : Nat → Prop} {rows : List Nat}

theorem pick (h : k < rows.length) (w : Least P k) :
    ask P Six.crews (rows.map Six.names) i ↔ eligible Six.crews (Six.names rows[k]) i := by
  constructor
  · rintro ⟨j,z,l,m,t⟩
    rw [l.unique w,List.getElem?_map,List.getElem?_eq_getElem h] at m
    exact Option.some.inj m ▸ t
  exact fun t => ⟨_,_,w,by rw [List.getElem?_map,List.getElem?_eq_getElem h]; rfl,t⟩

theorem selected (h : k < rows.length) (w : Least P k) :
    bookAt rows k < 4 ∧ Least (ask P Six.crews (rows.map Six.names)) (bookAt rows k) := by
  obtain ⟨le,vote,no⟩ := finds (p:=Six.names rows[k]) (n:=3) (by simp [Six.names])
  have z : bookAt rows k = first 3 (Six.names rows[k]) := by
    simp [bookAt,crew,List.getElem?_eq_getElem h]
  rw [z]
  have b := Nat.lt_succ_of_le le
  refine ⟨b,(pick h w).mpr (index.mpr ⟨b,vote⟩),?_⟩
  intro i l u
  exact no _ l (index.mp ((pick h w).mp u)).2

theorem panel_value (i : Nat) (h : i < 4) : (panelAt a)[i]? = some (a.testBit i) := by
  rw [panelAt,List.getElem?_map,List.getElem?_range h]
  rfl

theorem fallback (x : Nat → Bool) (mem : x ∈ rows.map Six.names) :
    ∃ i ∈ Six.crews, x i = true := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨3,by decide,by simp [Six.names]⟩

end Search

end Pinwheel.Collective.Flow.Return
