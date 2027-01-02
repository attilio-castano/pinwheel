import Pinwheel.Collective.ColorsSpread

/-! In a run costing t turns the only ways to spend two extra flags
are two more passes or two misses at whole-turn boundaries. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}

def Packed (k : Nat) (u : List Bool) :=
  Returns k (u++[false]) ∧ u.length ≤ (k+1)*laps k 0 u + 2

theorem runs (u : List Bool) : u = on u.length ∨ ∃ m v, u = on m ++ false::v := by
  induction u
  · exact Or.inl rfl
  rename_i b u ih
  cases b
  · exact Or.inr ⟨0,u,rfl⟩
  rcases ih with yes | ⟨m,v,eq⟩
  · exact Or.inl (by rw [List.length_cons,on,List.replicate_succ]; exact congrArg (true :: ·) yes)
  exact Or.inr ⟨m+1,v,by rw [eq]; simp only [on,List.replicate_succ,List.cons_append]⟩

theorem packedCut (hk : 3 ≤ k) (ok : Packed k (on m ++ false::v)) :
    m = (k+1)*(m/(k+1)) ∧ Returns k (v++[false]) ∧
    v.length ≤ (k+1)*laps k 0 v + 1 := by
  obtain ⟨active,bound⟩ := ok
  rw [List.append_assoc,List.cons_append] at active
  have rem := residue hk active
  rw [← List.singleton_append (x := false),← List.append_assoc] at active
  have fee := lap_bound k 0 v
  rw [before,laps] at bound
  simp only [List.length_append,on,List.length_replicate,List.length_cons,
    Nat.zero_add,Nat.mul_add] at bound
  have := Nat.div_add_mod m (k+1)
  refine ⟨by omega,?_,by omega⟩
  exact (cut hk active).tail active

theorem Packed.prefix (hk : 3 ≤ k) (h : Packed k u) :
    u = on ((k+1)*laps k 0 u) ∨ u = on ((k+1)*laps k 0 u+2) ∨
    ∃ p v, u = on ((k+1)*p) ++ false::v ∧ laps k 0 u = p + laps k 0 v ∧
      Returns k (v++[false]) ∧ v.length ≤ (k+1)*laps k 0 v + 1 := by
  rcases runs u with a | ⟨m,v,rfl⟩
  · have ok := h.1
    rw [a] at ok
    have rem := residue hk ok
    have len := Nat.div_add_mod u.length (k+1)
    rw [show laps k 0 u = u.length/(k+1) by rw [a,allLaps]; simp [on]]
    rcases rem with left | right
    · exact Or.inl (a.trans (congrArg on (by omega)))
    exact Or.inr (Or.inl (a.trans (congrArg on (by omega))))
  obtain ⟨eq,b,c⟩ := packedCut hk h
  exact Or.inr (Or.inr ⟨m/(k+1),v,by rw [← eq],by rw [before,laps,Nat.zero_add],b,c⟩)

theorem Packed.tight (hk : 3 ≤ k) (h : Packed k u)
    (size : u.length ≤ (k+1)*laps k 0 u) : u = on ((k+1)*laps k 0 u) := by
  rcases h.prefix hk with yes | two | ⟨p,v,hv,eq,_⟩
  · exact yes
  · have := congrArg List.length two
    simp only [on,List.length_replicate] at this
    omega
  have := lap_bound k 0 v
  rw [eq,Nat.mul_add,hv,List.length_append,on,List.length_replicate,List.length_cons] at size
  omega

theorem Packed.twoMisses (hk : 3 ≤ k) (h : Packed k u) (no : u ≠ on u.length)
    (wide : u.length ≠ (k+1)*laps k 0 u+1) :
    ∃ p q r, laps k 0 u = p+q+r ∧
      u = on ((k+1)*p) ++ false::(on ((k+1)*q) ++ false::on ((k+1)*r)) := by
  have ne (m) : u ≠ on m := by
    intro eq
    exact no (by rw [eq]; simp [on])
  rcases h.prefix hk with yes | two | ⟨p,v,hv,eq,ok,le⟩
  · exact absurd yes (ne _)
  · exact absurd two (ne _)
  have packed : Packed k v := ⟨ok,by omega⟩
  rcases packed.prefix hk with all | two | ⟨q,z,hz,cost,good,room⟩
  · have width := congrArg List.length hv
    rw [all] at width
    simp only [List.length_append,on,List.length_cons,List.length_replicate,
    ← Nat.add_assoc,← Nat.mul_add,← eq] at width
    exact absurd width wide
  · have := congrArg List.length two
    simp only [on,List.length_replicate] at this
    omega
  have tight : z.length ≤ (k+1)*laps k 0 z := by
    rw [cost,Nat.mul_add,hz,List.length_append,List.length_cons,on,List.length_replicate] at le
    omega
  refine ⟨p,q,laps k 0 z,by rw [eq,cost,Nat.add_assoc],?_⟩
  rw [hv,hz]
  exact congrArg (fun l => on ((k+1)*p) ++ false::(on ((k+1)*q) ++ false::l))
    (Packed.tight hk ⟨good,by omega⟩ tight)

end Pinwheel.Collective.Colors
