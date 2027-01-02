import Pinwheel.Collective.RadixOffer

/-! The decision word is an attained binary maximum. Preserve every tied maximizer. -/
namespace Pinwheel.Collective.Radix

open Inhibit

variable {ι : Type} {g : Group ι} {s : States ι} {i : ι} {o : ι → Bool}
  {xs ys : List (ι → Bool)} {k n x y t : Nat}
  {a b : Bool} {u v : List Bool}

def value : List Bool → Nat
  | [] => 0
  | b::w => 2^w.length*b.toNat + value w

def score (xs : List (ι → Bool)) (i : ι) := value (read xs i)

def best (g : Group ι) (s : States ι) (xs : List (ι → Bool)) := value (run g s xs).words

theorem fits (u : List Bool) : value u < 2^u.length := by
  induction u
  · decide
  rename_i a u ih
  cases a <;> simp [value,Nat.pow_succ] <;> omega

theorem exact_bits (len : u.length = v.length) : value u = value v ↔ u = v := by
  induction u generalizing v
  · cases v <;> simp at len ⊢
  rename_i a u ih
  cases v
  · simp at len
  rename_i b v
  simp at len
  have hu := fits u
  rw [len] at hu
  have hv := fits v
  specialize ih len
  cases a <;> cases b <;> simp [value,len,ih] <;> omega

theorem upper (h : Active g s) (hi : i ∈ g) (live : Live s i) :
    score xs i ≤ best g s xs := by
  induction xs generalizing s
  · exact Nat.le_refl _
  rename_i o xs ih
  unfold score best
  rw [answers]
  change value (o i :: read xs i) ≤ _
  rw [value,value,size]
  have len : (read xs i).length = xs.length := by simp [read]
  rw [len]
  by_cases e : o i = top g s o
  · rw [e]
    exact Nat.add_le_add_left (ih (h.step o) ((keep h hi).mpr ⟨live,e⟩)) _
  · have head := head_le (o:=o) hi live
    have hu := fits (read xs i)
    rw [len] at hu
    cases x : o i <;> cases y : top g s o <;> simp [x,y] at e head ⊢ <;> omega

theorem tied (h : Active g s) (hi : i ∈ g) :
    Live (run g s xs).finish i ↔ Live s i ∧ score xs i = best g s xs := by
  unfold score best
  rw [tie h hi,exact_bits (by simp [read,size])]

theorem attained (h : Active g s) (xs : List (ι → Bool)) :
    ∃ i ∈ g, Live s i ∧ score xs i = best g s xs := by
  obtain ⟨i,hi,hx⟩ := h.finish xs
  exact ⟨i,hi,(tied h hi).mp hx⟩

end Pinwheel.Collective.Radix
