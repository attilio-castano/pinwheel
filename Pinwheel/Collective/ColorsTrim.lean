import Pinwheel.Collective.ColorsTurns

/-! If everyone, including the empty offer, makes a whole turn, the
corresponding k+1 columns can be dropped from every program at once. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}

def turns (k : Nat) (w : Word n) (x : SetOf n) := laps k 0 (read w x)

structure Trim (k : Nat) (w t : Word n) (d : Nat) : Prop where
  phase : ∀ x q, q ≤ k → run k q (read w x) = run k q (read t x)
  returns : ∀ x, Returns k (read w x) ↔ Returns k (read t x)
  price : ∀ x, turns k w x = turns k t x + d
  width : w.length = t.length + (k+1)*d

theorem removeOne (hk : 3 ≤ k) (pos : 0 < turns k w empty) :
    ∃ t, Trim k w t 1 := by
  obtain ⟨u,z,h⟩ := findTurn pos
  change read w empty = u ++ (on (k+1) ++ z) at h
  obtain ⟨l,v,rfl,_,mid⟩ := List.map_eq_append_iff.mp h
  obtain ⟨c,r,rfl,high,_⟩ := List.map_eq_append_iff.mp mid
  have sep (x : SetOf n) : read (l++(c++r)) x = read l x ++ (on (k+1) ++ read r x) := by
    rw [seq,seq,universalOn high x]
  refine ⟨l++r,?_,?_,?_,?_⟩
  · intro x q le
    rw [sep,seq,unchanged hk le]
  · intro x
    rw [sep,seq,sameRun hk]
  · intro x
    rw [turns,turns,sep,seq,subtractTurn]
  have len := congrArg List.length high
  simp only [List.length_map,on,List.length_replicate] at len
  simp [len]
  omega

theorem shave (hk : 3 ≤ k) (enough : d ≤ turns k w empty) :
    ∃ t, Trim k w t d := by
  induction d generalizing w
  · exact ⟨w,fun _ _ _ => rfl,fun _ => Iff.rfl,fun _ => rfl,by simp⟩
  rename_i d ih
  obtain ⟨s,first⟩ := removeOne hk (by omega : 0 < turns k w empty)
  obtain ⟨t,next⟩ := ih (show d ≤ turns k s empty by rw [first.price] at enough; omega)
  refine ⟨t,fun x q le => (first.phase x q le).trans (next.phase x q le),
    fun x => (first.returns x).trans (next.returns x),?_,?_⟩
  · intro x
    rw [first.price,next.price,Nat.add_assoc]
  rw [first.width,next.width,Nat.mul_one,Nat.mul_succ]
  omega

theorem trim (hk : 3 ≤ k) (w : Word n) :
    ∃ t, Trim k w t (turns k w empty) ∧ turns k t empty = 0 := by
  obtain ⟨t,red⟩ := shave hk (Nat.le_refl (turns k w empty))
  exact ⟨t,red,by have := red.price empty; omega⟩

end Pinwheel.Collective.Colors
