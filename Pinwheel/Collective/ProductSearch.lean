import Pinwheel.Collective.TriangleMinimum

/-! A necessary test on the two families of labels of invertible matrices.
A family contains six 6-bit masks. A set of their possible intersections
fits in one 64-bit bitmap. Use natural numbers for kernel reduction.
The witness target checks the empty result. -/
namespace Pinwheel.Collective.Triangle.Search

abbrev Family := List Nat

def cols : Family := [63,31,47,55,59,61,62,15,23,27,29,30,39,43,45,46,51,53,54,57,58,60]
def all := List.range 64

def flip (i x : Nat) :=
  if ((x >>> i) ^^^ (x >>> (i+1))) &&& 1 == 0 then x else x ^^^ (3 <<< i)

-- A transposition stabilizing the current family must not put
-- the first feasible extension before the chosen one.
def canonical (f : Family) (x : Nat) (tail : Family) :=
  [0,1,2,3,4].all fun i =>
    let y := flip i x
    y == x || tail.contains y || !(f.all fun z => f.contains (flip i z))

def hits (m : Nat) (f : Family) := f.map fun x => m &&& x

def distinct (f : Family) (m : Nat) :=
  (hits m f).eraseDups.length == 6

def apart (f : Family) (x y : Nat) := f.all fun z => (x &&& z) != (y &&& z)

def packed (vs : Family) := vs.foldr (fun x m => m ||| 1 <<< x) 0
def cube (m : Nat) := packed (all.filter fun x => m &&& x == x)
def reserved (f g : Family) := packed (f.flatMap fun x => hits x g)

-- All masks in the pool have weight at least four. The first
-- seven have weight five or six.
def light (m : Nat) := !(cols.take 7 |>.contains m)
def closed (f g : Family) (r : Nat) := f.all fun x =>
  !light x || (r &&& cube x) == packed (hits x g)

-- A nonzero rank-one matrix times the six units never gives a unit,
-- and each product occurs at most twice.
def nonzero (g : Family) (r x : Nat) :=
  let list := hits x g
  !(list.any fun y => (r >>> y) &&& 1 == 1) &&
    list.all fun y => decide (list.count y ≤ 2)

def room (g : Family) (r : Nat) :=
  let permitted := all.filter (nonzero g r)
  g.all fun y => decide (9 ≤ (hits y permitted).eraseDups.length)

def fit (f g : Family) :=
  let r := reserved f g
  closed f g r && closed g f r && room f r && room g r

-- Stop at the first passing extension if any.
def trial (test : Nat → Family → Bool) : Family → Bool
  | [] => false
  | x::xs => test x xs || trial test xs

def column (f : Family) : Nat → Family → Family → Bool
  | 0, g, _ => fit f g
  | n+1, g, pool => trial (fun x xs =>
      decide (n ≤ xs.length) &&
      column f n (x::g) (xs.filter (apart f x))) pool

def row : Nat → Family → Family → Bool
  | 0, f, _ => column f 6 [] (cols.filter (distinct f))
  | n+1, f, pool => trial (fun x xs =>
      decide (n ≤ xs.length) && canonical f x xs &&
      row n (x::f) xs) pool

end Pinwheel.Collective.Triangle.Search
