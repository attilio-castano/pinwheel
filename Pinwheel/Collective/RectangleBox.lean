import Pinwheel.Collective.RectangleWalsh

/-! Mixing on a rectangle. The sign matrix is the parity of the overlapping coordinates. -/
namespace Pinwheel.Collective.Rectangle

variable {n m : Nat} {u v w : Label → Int} {x y : Label} {s t : Int}

abbrev Board := Label → Label → Int

structure Box where
  a : Label → Bool
  b : Label → Bool

variable {r q : Box} {f g h : Board}

def Box.holds (r : Box) (x y : Label) := r.a x && r.b y

def Box.inter (r q : Box) : Box := ⟨fun x => r.a x && q.a x,fun y => r.b y && q.b y⟩

def whole : Box := ⟨fun _ => true,fun _ => true⟩

def restrict (r : Box) (f : Board) : Board := fun x y =>
  if r.holds x y then f x y else 0

def bit (a : Label → Bool) : Label → Int := fun x => if a x then 1 else 0

def mass (n : Nat) (r : Box) (f : Board) := sum n (fun x => sum n (restrict r f x))

def ones : Board := fun _ _ => 1

theorem indicator : restrict r f x y = bit r.a x * (f x y * bit r.b y) := by
  cases l : r.a x <;> cases k : r.b y <;> simp [bit,restrict,Box.holds,l,k]

theorem weights : mass n r f =
    sum n (twist (bit r.a) (fun x => sum n (fun y => f x y * bit r.b y))) := by
  have v (x : Label) : restrict r f x = fun y => bit r.a x * (f x y * bit r.b y) :=
    funext fun _ => indicator
  simp only [mass,v,left]
  rfl

theorem squareBit (a : Label → Bool) : square (bit a) = bit a := by
  funext x
  cases e : a x <;> simp [square,bit,e]

theorem area : mass n r ones = sum n (bit r.a) * sum n (bit r.b) := by
  rw [weights]
  simp only [ones,Int.one_mul]
  exact right

theorem discrepancy : mass n r matrix * mass n r matrix ≤ size n * mass n r ones := by
  have h := cauchy (n:=n) (u:=bit r.a) (v:=walsh n (bit r.b))
  rw [parseval,squareBit,squareBit,Int.mul_left_comm] at h
  rw [area,weights]
  exact h

theorem certificate : 2*t*mass n r matrix ≤ mass n r ones + t*t*size n := by
  exact affine discrepancy positive t

theorem total : mass n whole ones = size n * size n := by
  rw [area]
  unfold whole bit
  simp [constant]

end Pinwheel.Collective.Rectangle
