import Pinwheel.Collective.RectangleGroup

/-! Compose any static groups of eligibility votes and ask for the parity of the group answers. -/
namespace Pinwheel.Collective.Rectangle

variable {n m : Nat} {u v w : Label → Int} {x y : Label} {s t : Int}
variable {r q : Box} {f g h : Board}
variable {f' g' : Board} {a b : Int}
variable {l : List Box} {ls : List (List Box)}

def read : List (List Box) → Label → Label → Bool
  | [],_,_ => false
  | l::ls,x,y => active l x y ^^ read ls x y

def Correct (n : Nat) (ls : List (List Box)) :=
  ∀ x y, x.length = n → y.length = n → read ls x y = dot x y

def netAll : List (List Box) → Board
  | [] => matrix
  | l::ls => net l (netAll ls)

def grossAll : List (List Box) → Board
  | [] => ones
  | l::ls => gross l (grossAll ls)

def complexity : List (List Box) → Int
  | [] => 1
  | l::ls => factor l * complexity ls

def gain (ls : List (List Box)) (x y : Label) :=
  sign (read ls x y) * matrix x y * netAll ls x y

theorem wholePrice : Price n (complexity ls) (netAll ls) (grossAll ls) := by
  induction ls
  · exact atom
  rename_i l ls ih
  exact ih.group l

theorem netStep : gain (l::ls) x y =
    sign (active l x y) * (1-2*hits l x y) * gain ls x y := by
  simp only [gain,read,signMul,netAll,net]
  grind

theorem scale {a b c d : Int} (i : 1 ≤ a) (j : 0 ≤ b) (k : b ≤ 3*a)
    (p : 1 ≤ c) (q : 0 ≤ d) (r : d ≤ 3^m*c) :
    1 ≤ a*c ∧ 0 ≤ b*d ∧ b*d ≤ 3^(m+1)*(a*c) := by
  have e := Int.mul_le_mul k r q (by omega)
  have f := Int.mul_pos (show 0 < a by omega) (show 0 < c by omega)
  refine ⟨by omega,Int.mul_nonneg j q,?_⟩
  rw [Int.pow_succ]
  grind

theorem margin : 1 ≤ gain ls x y ∧ 0 ≤ grossAll ls x y ∧
    grossAll ls x y ≤ 3^ls.length * gain ls x y := by
  induction ls
  · simp [gain,read,netAll,grossAll,ones,matrix,sign]
    split <;> simp
  rename_i l ls ih
  obtain ⟨i,k⟩ := costVote (l:=l) (x:=x) (y:=y)
  rw [netStep,List.length_cons,grossAll,gross]
  have b : 0 ≤ hits l x y := Int.natCast_nonneg _
  exact scale i (by omega) k ih.1 ih.2.1 ih.2.2

theorem Correct.valid (e : Correct n ls) (a : x.length = n) (b : y.length = n) :
    1 ≤ netAll ls x y ∧ grossAll ls x y ≤ 3^ls.length * netAll ls x y := by
  obtain ⟨p,_,q⟩ := margin (ls:=ls) (x:=x) (y:=y)
  simp only [gain,matrix,e _ _ a b,signTwice,Int.one_mul] at p q
  exact ⟨p,q⟩

end Pinwheel.Collective.Rectangle
