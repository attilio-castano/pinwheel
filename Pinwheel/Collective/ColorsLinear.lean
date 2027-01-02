import Pinwheel.Collective.ColorsLoss

/-! When k ≥ 4, the two incomplete turns on either side are safe
separately. Without any intervening gap their sum causes a collision. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m i j : Nat} {u v : List Bool} {w : Word n}

def chunk (k : Nat) (i : Fin n) : Word n :=
  List.replicate (k+1) (literal i)

def asks (k : Nat) (xs : List (Fin n)) : Word n := xs.flatMap (chunk k)

def line (n k : Nat) : Word n :=
  fixed n (on 2) ++ asks k (List.finRange n) ++ fixed n (on 2 ++ [false])

theorem readChunk (k : Nat) (i : Fin n) (x : SetOf n) :
    read (chunk k i) x = if x i then on (k+1) else off (k+1) := by
  cases h : x i <;> simp [chunk,read,literal,List.map_replicate,on,off,h]

theorem readAsks (k : Nat) (i : Fin n) (xs) (x : SetOf n) :
    read (asks k (i::xs)) x =
      (if x i then on (k+1) else off (k+1)) ++ read (asks k xs) x := by
  rw [asks,List.flatMap_cons,seq,readChunk]
  rfl

theorem joint (hk : 3 ≤ k) (xs : List (Fin n)) (x : SetOf n) :
    Returns k (read (asks k xs) x) := by
  induction xs
  · exact repeat_R hk 0
  rename_i i xs ih
  rw [readAsks]
  split
  · exact (lap_returns hk).seq ih
  exact (repeat_R hk _).seq ih

theorem absent (hk : 3 ≤ k) (xs : List (Fin n)) (x : SetOf n)
    (miss : ¬∀ i ∈ xs, x i = true) :
    Returns k (on 2 ++ read (asks k xs) x) := by
  induction xs
  · simp at miss
  rename_i i xs ih
  rw [readAsks]
  cases h : x i
  · have start : on 2 ++ off (k+1) = cell .swap ++ off k := by
      rw [off,List.replicate_succ]
      rfl
    rw [if_neg (by decide),← List.append_assoc,start]
    exact ((swap_returns hk).seq (repeat_R hk k)).seq (joint hk xs x)
  have commute : on 2 ++ on (k+1) = on (k+1) ++ on 2 := by
    rw [on,on,List.replicate_append_replicate,List.replicate_append_replicate,Nat.add_comm]
  rw [if_pos rfl,← List.append_assoc,commute,List.append_assoc]
  apply (lap_returns hk).seq
  apply ih
  intro all
  apply miss
  simpa [h] using all

theorem cover (k : Nat) (xs : List (Fin n)) :
    read (asks k xs) full = on ((k+1)*xs.length) := by
  induction xs
  · rfl
  rename_i i xs ih
  rw [readAsks,if_pos (show full i = true from rfl),ih,List.length_cons,Nat.mul_succ]
  rw [on,on,on,List.replicate_append_replicate,Nat.add_comm]

theorem fourLost (hk : 4 ≤ k) : Lost k (on 4 ++ [false]) := by
  have a := pass_run (q := k-4) (k := k) (n := 4) (by omega) (by omega) (by omega)
  have b := pass_run (q := k-2) (k := k) (n := 4) (by omega) (by omega) (by omega)
  refine ⟨k-4,k-2,by omega,by omega,by omega,?_⟩
  rw [join,join,show run k (k-4) (on 4) = k by omega,show run k (k-2) (on 4) = 1 by omega]
  simp [run,move]
  grind

theorem hit (hk : 4 ≤ k) (xs : List (Fin n)) :
    Lost k (on 2 ++ read (asks k xs) full ++ (on 2 ++ [false])) := by
  have r : 3 ≤ k := by omega
  have commute : on 2 ++ read (asks k xs) full = read (asks k xs) full ++ on 2 := by
    rw [cover,on,on,List.replicate_append_replicate,List.replicate_append_replicate,Nat.add_comm]
  rw [commute,List.append_assoc]
  exact (fourLost hk).prefix (joint r xs full)

theorem linear (n : Nat) (hk : 4 ≤ k) :
    Selective k (line n k) ∧ (line n k).length = (k+1)*n+5 := by
  have r : 3 ≤ k := by omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [line,seq,seq,fixed_read,fixed_read]
    exact hit hk _
  · intro x ne
    rw [line,seq,seq,fixed_read,fixed_read]
    refine (absent r _ x ?_).seq (swap_returns r)
    exact fun all => ne (funext fun i => all i (List.mem_finRange i))
  rw [← width (line n k) full,line,seq,seq,fixed_read,fixed_read,cover]
  simp [on]

end Pinwheel.Collective.Colors
