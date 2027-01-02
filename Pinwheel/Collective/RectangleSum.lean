import Pinwheel.Collective.CheckpointCorner

/-! Discrete sums over all binary labels. All subsequent energy comparisons use exact integers. -/
namespace Pinwheel.Collective.Rectangle

abbrev Label := List Bool

variable {n m : Nat} {u v w : Label → Int} {x y : Label} {s t : Int}

def sum : Nat → (Label → Int) → Int
  | 0,f => f []
  | n+1,f => sum n (fun xs => f (false::xs)) + sum n (fun xs => f (true::xs))

def size (n : Nat) := (2 : Int)^n

def square (f : Label → Int) := fun x => f x * f x

def twist (f g : Label → Int) := fun x => f x * g x

theorem mono (h : ∀ x, x.length = n → u x ≤ v x) : sum n u ≤ sum n v := by
  induction n generalizing u v
  · exact h [] rfl
  rename_i n ih
  rw [sum,sum]
  apply Int.add_le_add
  · exact ih (fun x l => h _ (congrArg Nat.succ l))
  · exact ih (fun x l => h _ (congrArg Nat.succ l))

theorem add : sum n (fun x => u x + v x) = sum n u + sum n v := by
  induction n generalizing u v
  · rfl
  rename_i n ih
  rw [sum,sum,sum,ih (u:=fun x => u (false::x)) (v:=fun x => v (false::x)),
    ih (u:=fun x => u (true::x)) (v:=fun x => v (true::x))]
  omega

theorem left : sum n (fun x => s * u x) = s * sum n u := by
  induction n generalizing u
  · rfl
  rename_i n ih
  rw [sum,sum,Int.mul_add,ih (u:=fun x => u (false::x)),ih (u:=fun x => u (true::x))]

theorem right : sum n (fun x => u x * s) = sum n u * s := by
  simp only [Int.mul_comm _ s,left]

theorem sub : sum n (fun x => u x - v x) = sum n u - sum n v := by
  induction n generalizing u v
  · rfl
  rename_i n ih
  rw [sum,sum,sum,ih (u:=fun x => u (false::x)) (v:=fun x => v (false::x)),
    ih (u:=fun x => u (true::x)) (v:=fun x => v (true::x))]
  omega

theorem constant : sum n (fun _ => s) = size n * s := by
  induction n
  · simp [sum,size]
  rename_i n ih
  rw [sum,ih]
  unfold size
  rw [Int.pow_succ]
  grind

theorem positive : 0 < size n := by
  exact Int.pow_pos (by decide)

theorem up : size (n+1) = 2*size n := by
  rw [size,size,Int.pow_succ,Int.mul_comm]

end Pinwheel.Collective.Rectangle
