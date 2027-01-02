import Pinwheel.Collective.RadixCompare

/-! A timed comparison remembers a length, an order, and the depth of every split. -/
namespace Pinwheel.Collective.Radix

open Inhibit

variable {ι : Type} {g : Group ι} {s : States ι} {i : ι} {o : ι → Bool}
  {xs ys : List (ι → Bool)} {k n x y t : Nat}
  {a b : Bool} {u v : List Bool}
  {zs : List (ι → Bool)} {j : ι}

def width (xs : Contest ι) (i j : ι) := bits (score xs i ^^^ score xs j)

def Timed (xs ys : Contest ι) :=
  xs.length = ys.length ∧ ∀ g s, Active g s → ∀ i ∈ g,
    (run g s xs).relayHits i = (run g s ys).relayHits i ∧
    (run g s xs).detectorHits i = (run g s ys).detectorHits i

theorem short {x : Nat} (e : x < 2^n) : bits x ≤ n := by
  by_cases z : x = 0
  · simp [bits,z]
  rw [bits,if_neg z]
  have p := (Nat.log2_eq_iff z).mp (rfl : x.log2 = x.log2)
  by_cases h : n ≤ x.log2
  · have h' := Nat.pow_le_pow_right (n:=2) (by decide) h
    omega
  omega

theorem room (xs : Contest ι) (i j : ι) : width xs i j ≤ xs.length := by
  apply short
  exact Nat.xor_lt_two_pow (range xs i) (range xs j)

theorem symmetric (xs : Contest ι) (i j : ι) : width xs i j = width xs j i := by
  unfold width
  rw [Nat.xor_comm]

theorem size_cons (o : ι → Bool) (xs : Contest ι) (i j : ι) :
    width (o::xs) i j = if o i = o j then width xs i j else xs.length+1 := by
  unfold width
  rw [score_cons,score_cons]
  cases o i <;> cases o j <;> simp [shared (range xs i) (range xs j),loss_size (range xs i) (range xs j)]
  rw [Nat.xor_comm,loss_size (range xs j) (range xs i)]

theorem zero : width xs i j = 0 ↔ score xs i = score xs j := by
  simp [width,bits]
  constructor
  · intro e
    rw [← Nat.xor_zero (score xs i),← e,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · intro e; rw [e,Nat.xor_self]

theorem append (xs ys : Contest ι) (i j : ι) :
    width (xs++ys) i j = if score xs i = score xs j then width ys i j
      else width xs i j + ys.length := by
  simp only [← zero]
  induction xs
  · simp [score,width,read,value,bits]
  · rename_i o xs ih
    rw [List.cons_append,size_cons,size_cons,ih,List.length_append]
    split <;> simp [Nat.add_assoc,Nat.add_comm 1]

end Pinwheel.Collective.Radix
