import Pinwheel.Collective.RectangleBox

/-! A certificate survives addition, reversal of sign and restriction to any further vote. -/
namespace Pinwheel.Collective.Rectangle

variable {n m : Nat} {u v w : Label → Int} {x y : Label} {s t : Int}
variable {r q : Box} {f g h : Board}
variable {f' g' : Board} {a b : Int}

def plus (f g : Board) : Board := fun x y => f x y + g x y

def times (a : Int) (f : Board) : Board := fun x y => a * f x y

def Price (n : Nat) (a : Int) (f g : Board) :=
  ∀ (r : Box) (t : Int), 2*t*mass n r f ≤ mass n r g + t*t*size n*a

theorem massMono (e : ∀ x y, x.length = n → y.length = n → f x y ≤ g x y) :
    mass n whole f ≤ mass n whole g := by
  apply mono
  intro x l
  apply mono
  intro y m
  exact e x y l m

theorem massPlus : mass n r (plus f g) = mass n r f + mass n r g := by
  have e (x : Label) : restrict r (plus f g) x = fun y => restrict r f x y + restrict r g x y := by
    funext y
    cases b : r.holds x y <;> simp [restrict,plus,b]
  unfold mass
  simp only [e,add]

theorem massTimes : mass n r (times a f) = a * mass n r f := by
  have e (x : Label) : restrict r (times a f) x = fun y => a*restrict r f x y := by
    funext y
    cases b : r.holds x y <;> simp [restrict,times,b]
  unfold mass
  simp only [e,left]

theorem massInter : mass n r (restrict q f) = mass n (r.inter q) f := by
  have e : restrict r (restrict q f) = restrict (r.inter q) f := by
    funext x y
    simp [restrict,Box.inter,Box.holds]
    grind
  rw [mass,mass,e]

theorem atom : Price n 1 matrix ones := by
  intro r t
  rw [Int.mul_one]
  exact certificate

theorem Price.join (u : Price n a f g) (v : Price n b f' g') :
    Price n (a+b) (plus f f') (plus g g') := by
  intro r t
  rw [massPlus,massPlus,Int.mul_add,Int.mul_add _ a]
  have x := u r t
  have y := v r t
  omega

theorem Price.neg (u : Price n a f g) : Price n a (times (-1) f) g := by
  intro r t
  rw [massTimes]
  have x := u r (-t)
  grind

theorem Price.mask (u : Price n a f g) (q : Box) : Price n a (restrict q f) (restrict q g) := by
  intro r t
  rw [massInter,massInter]
  exact u _ _

end Pinwheel.Collective.Rectangle
