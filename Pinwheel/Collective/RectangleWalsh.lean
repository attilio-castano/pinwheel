import Pinwheel.Collective.RectangleEnergy

/-! Orthogonality by splitting each binary label at the leading bit. -/
namespace Pinwheel.Collective.Rectangle

variable {n m : Nat} {u v w : Label → Int} {x y : Label} {s t : Int}

def dot : Label → Label → Bool
  | a::x,b::y => (a && b) ^^ dot x y
  | _,_ => false

def sign (b : Bool) : Int := if b then -1 else 1

def matrix (x y : Label) := sign (dot x y)

def half (u : Label → Int) (a : Bool) := fun x => u (a::x)

def walsh (n : Nat) (u : Label → Int) := fun x => sum n (fun y => matrix x y * u y)

variable {a b : Bool}

theorem signMul : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> decide

theorem signTwice : sign a * sign a = 1 := by
  cases a <;> decide

theorem extend : matrix (a::x) (b::y) = sign (a && b) * matrix x y := by
  exact signMul

theorem splitHalf : sum n (fun y => matrix (a::x) (b::y) * u (b::y)) =
    sign (a && b) * walsh n (half u b) x := by
  simp only [extend,Int.mul_assoc,left]
  rfl

theorem first : walsh (n+1) u (false::x) =
    walsh n (half u false) x + walsh n (half u true) x := by
  unfold walsh
  rw [sum,splitHalf,splitHalf]
  simp [sign,walsh]

theorem second : walsh (n+1) u (true::x) =
    walsh n (half u false) x - walsh n (half u true) x := by
  unfold walsh
  rw [sum,splitHalf,splitHalf]
  simp [sign,walsh,Int.sub_eq_add_neg]

theorem tile : square (walsh (n+1) u) (false::x) + square (walsh (n+1) u) (true::x) =
    2 * (square (walsh n (half u false)) x + square (walsh n (half u true)) x) := by
  unfold square
  rw [first,second]
  grind

theorem parseval : sum n (square (walsh n u)) = size n * sum n (square u) := by
  induction n generalizing u
  · simp [square,sum,walsh,matrix,sign,dot,size]
  rename_i n ih
  rw [sum,←add,up]
  simp only [tile,left,add,ih]
  rw [sum]
  unfold square half
  grind

end Pinwheel.Collective.Rectangle
