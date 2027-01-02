import Pinwheel.Collective.AxesRetain

/-! The early output is the union of the two odd parities. The late output is arbitrary. -/
namespace Pinwheel.Collective.Axes

open Rectangle (Label Box Board dot sum size mass whole matrix votes hits active Correct)
variable {n d e : Nat} {x z y u v : Label} {l : List Box} {r q : Box}
open Rectangle (collapse Supported Wired)
open Coincidence (Banks hit Coded)
variable {fs : List (Label → Bool)} {b : Banks}

def early (d : Nat) (x y : Label) :=
  dot (x.take d) (y.take d) || dot (x.drop d) (y.drop d)

def Fixed (d e : Nat) (l : List Box) :=
  ∀ x y : Label, x.length = d+e → y.length = d+e → active l x y = early d x y

theorem rightZero : dot x (zero n) = false := by
  induction n generalizing x
  · cases x <;> rfl
  rename_i n ih
  cases x <;> simp [zero,List.replicate_succ,dot]
  exact ih

theorem splitCode (a : x.length = d) (t : y.length = d) :
    early d (x++z) (y++v) = (dot x y || dot z v) := by
  have px : (x++z).take d = x := a ▸ List.take_left
  have py : (y++v).take d = y := t ▸ List.take_left
  have qx : (x++z).drop d = z := a ▸ List.drop_left
  have qy : (y++v).drop d = v := t ▸ List.drop_left
  rw [early,px,py,qx,qy]

theorem disjoint (h : Fixed d e l) : Split d e l := by
  constructor
  · intro x z y a p t
    rw [h _ _ (by simp [a,p]) (by simp [t,zeros]),splitCode a t,rightZero,Bool.or_false]
  intro x z v a p t
  rw [h _ _ (by simp [a,p]) (by simp [zeros,t]),splitCode a zeros,rightZero,Bool.false_or]

theorem dense (c : Wired (d+e) fs l) (h : Fixed d e l) :
    Fixed d e (collapse (d+e) fs.dropLast l) := by
  have a : Supported (d+e) fs.dropLast l := by
    apply c.noUnit
    intro y b
    refine ⟨zero d++zero e,by simp [zeros],?_⟩
    rw [h _ _ (by simp [zeros]) b,early]
    rw [show (zero d++zero e).take d = zero d by simp [zero],
      show (zero d++zero e).drop d = zero e by simp [zero]]
    simp only [zero,Rectangle.dotZero,Bool.false_or]
  intro x y a' b
  rw [Rectangle.compressed a a' b,h _ _ a' b]

end Pinwheel.Collective.Axes
