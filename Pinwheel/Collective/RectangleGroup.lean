import Pinwheel.Collective.RectanglePrice

/-! One OR readout of r possibly overlapping tests costs a factor of 1 + 2r in the certificate. -/
namespace Pinwheel.Collective.Rectangle

variable {n m : Nat} {u v w : Label → Int} {x y : Label} {s t : Int}
variable {r q : Box} {f g h : Board}
variable {f' g' : Board} {a b : Int}
variable {l : List Box} {ls : List (List Box)}

def hits (l : List Box) (x y : Label) : Int :=
  (l.countP fun r => r.holds x y : Nat)

def active (l : List Box) (x y : Label) :=
  l.any fun r => r.holds x y

def net (l : List Box) (f : Board) : Board := fun x y => (1-2*hits l x y)*f x y

def gross (l : List Box) (f : Board) : Board := fun x y => (1+2*hits l x y)*f x y

def factor (l : List Box) := 1+2*(l.length : Int)

theorem insertNet : net (r::l) f = plus (net l f)
    (plus (restrict r (times (-1) f)) (restrict r (times (-1) f))) := by
  funext x y
  cases e : r.holds x y <;> simp [hits,net,plus,times,restrict,e] <;> grind

theorem insertGross : gross (r::l) g = plus (gross l g)
    (plus (restrict r g) (restrict r g)) := by
  funext x y
  cases e : r.holds x y <;> simp [hits,gross,plus,restrict,e] <;> grind

theorem Price.group (h : Price n a f g) (l : List Box) :
    Price n (factor l*a) (net l f) (gross l g) := by
  induction l
  · have e : net [] f = f := by funext x y; simp [net,hits]
    have b : gross [] g = g := by funext x y; simp [gross,hits]
    simpa [e,b,factor] using h
  rename_i r l ih
  have e : factor (r::l) * a = factor l*a+(a+a) := by
    simp [factor]
    grind
  rw [insertNet,insertGross,e]
  exact ih.join ((h.neg.mask r).join (h.neg.mask r))

theorem positiveVotes : active l x y = true ↔ 0 < hits l x y := by
  simp [active,hits,List.countP_pos_iff]

theorem costVote : 1 ≤ sign (active l x y) * (1-2*hits l x y) ∧
    1+2*hits l x y ≤ 3*(sign (active l x y) * (1-2*hits l x y)) := by
  have h := positiveVotes (l:=l) (x:=x) (y:=y)
  have a : 0 ≤ hits l x y := Int.natCast_nonneg _
  cases e : active l x y <;> simp [e,sign] at h ⊢ <;> omega

end Pinwheel.Collective.Rectangle
