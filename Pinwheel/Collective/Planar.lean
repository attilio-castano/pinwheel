import Pinwheel.Collective.FrontCaps

/-! Least routes through a strip with an arbitrary local restriction on every step. -/
namespace Pinwheel.Collective.Planar

open Synthesis

abbrev Track := Nat → Int
abbrev Paths := Int → Int → Track

structure Layout where
  k : Int
  h : Int
  n : Nat
  P : Map
  Q : Map
  H : Map
  src : Front.Placement k h P
  dst : Front.Placement k h Q
  cap : Catalan.Offer h h H

structure Grid extends Layout where
  edge : Nat → Int → Int → Prop

instance : Coe Grid Layout := ⟨Grid.toLayout⟩

structure Cell (D : Layout) (i j : Int) : Prop where
  lo : 0 ≤ i
  hi : i < D.h
  le : i ≤ j
  reach : j ≤ D.H i

structure Walk (D : Grid) (p : Track) : Prop where
  motion : ∀ t, t < D.n → p t ≤ p (t+1) ∧ p (t+1) ≤ p t+1
  allowed : ∀ t, t < D.n → D.edge t (p t) (p (t+1))

structure Path (D : Grid) (i j : Int) (p : Track) extends Walk D p where
  start : p 0 = D.P i
  finish : p D.n = D.Q j

def Below (D : Grid) (p q : Track) := ∀ t, t ≤ D.n → p t < q t

def Clears (D : Grid) (G : Paths) (i j : Int) (p : Track) :=
  ∀ a b, Cell D a b → a < i → b < j → Below D (G a b) p

structure Ordered (D : Grid) (G : Paths) : Prop where
  path : ∀ {i j}, Cell D i j → Path D i j (G i j)
  earlier : ∀ {i j}, Cell D i j → Clears D G i j (G i j)

structure Least (D : Grid) (G : Paths) extends Ordered D G where
  least : ∀ {i j}, Cell D i j → ∀ {p}, Path D i j p → Clears D G i j p →
    ∀ t, t ≤ D.n → G i j t ≤ p t

section
variable {D : Layout} {i j a b : Int}

theorem Cell.top (c : Cell D i j) : j < D.h := by
  exact Int.lt_of_le_of_lt c.reach (D.cap.delay i c.lo c.hi).2.2

theorem Cell.row (c : Cell D i j) (l : i ≤ b) (r : b ≤ j) : Cell D i b := by
  exact ⟨c.lo,c.hi,l,Int.le_trans r c.reach⟩

theorem Cell.corner (c : Cell D i j) (l : i ≤ a) (r : a ≤ j) : Cell D a j := by
  have := c.top; have := c.lo
  exact ⟨by omega,by omega,r,Int.le_trans c.reach (D.cap.fifo _ _ c.lo l (by omega))⟩

theorem Layout.positive (D : Layout) : 0 < D.k := by
  have := D.src.labels; have := D.src.size; omega

end

variable {D : Grid} {p q r : Track} {G : Paths} {i j a b u v x y : Int} {t z : Nat}

theorem Walk.select (l : Walk D p) (h : Walk D q)
    (e : ∀ t, t < D.n → (r t = p t ∧ r (t+1) = p (t+1)) ∨
      (r t = q t ∧ r (t+1) = q (t+1))) : Walk D r := by
  constructor
  · intro t z; have := l.motion t z; have := h.motion t z; have := e t z; omega
  intro t z
  rcases e t z with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]; exact l.allowed t z
  rw [a,b]; exact h.allowed t z

theorem Walk.min (l : Walk D p) (h : Walk D q) : Walk D (fun t => Min.min (p t) (q t)) := by
  apply l.select h
  intro t z; have := l.motion t z; have := h.motion t z; omega

theorem Walk.max (l : Walk D p) (h : Walk D q) : Walk D (fun t => Max.max (p t) (q t)) := by
  apply l.select h
  intro t z; have := l.motion t z; have := h.motion t z; omega

def before (p q : Track) (z t : Nat) :=
  if t ≤ z then min (p t) (q t) else p t

def after (p q : Track) (z t : Nat) :=
  if z ≤ t then min (p t) (q t) else p t

theorem Path.before (l : Path D i j p) (h : Path D a b q) (start : i ≤ a)
    (hit : p z ≤ q z) (time : z ≤ D.n) : Path D i j (Planar.before p q z) := by
  refine ⟨?_,?_,?_⟩
  · apply l.select (l.min h.toWalk)
    intro t _
    by_cases eq : z = t
    · subst z; unfold Planar.before; split <;> split <;> omega
    unfold Planar.before; split <;> split <;> omega
  · have := D.src.mono start; simp [Planar.before,l.start,h.start,Int.min_eq_left this]
  have := l.finish; unfold Planar.before; split
  · have eq : D.n = z := by omega
    rw [← eq] at hit; omega
  exact this

theorem Path.after (l : Path D i j p) (h : Path D a b q) (finish : j ≤ b)
    (hit : p z ≤ q z) (time : z ≤ D.n) : Path D i j (Planar.after p q z) := by
  refine ⟨?_,?_,?_⟩
  · apply l.select (l.min h.toWalk)
    intro t _
    by_cases eq : z = t+1
    · subst z; unfold Planar.after; split <;> split <;> omega
    unfold Planar.after; split <;> split <;> omega
  · have := l.start; unfold Planar.after; split
    · have eq : 0 = z := by omega
      rw [← eq] at hit; omega
    exact this
  have := D.dst.mono finish; simp [Planar.after,time,l.finish,h.finish,Int.min_eq_left this]

theorem Path.min (l : Path D i j p) (h : Path D a b q) (start : i ≤ a) (finish : j ≤ b) :
    Path D i j (fun t => Min.min (p t) (q t)) := by
  refine ⟨l.toWalk.min h.toWalk,?_,?_⟩
  · rw [l.start,h.start,Int.min_eq_left (D.src.mono start)]
  rw [l.finish,h.finish,Int.min_eq_left (D.dst.mono finish)]

theorem Path.max (l : Path D i j p) (h : Path D a b q) (start : i ≤ a) (finish : b ≤ j) :
    Path D a j (fun t => Max.max (p t) (q t)) := by
  refine ⟨l.toWalk.max h.toWalk,?_,?_⟩
  · rw [l.start,h.start,Int.max_eq_right (D.src.mono start)]
  rw [l.finish,h.finish,Int.max_eq_left (D.dst.mono finish)]

theorem Least.monotone (g : Least D G) (l : Cell D i j) (r : Cell D a b) (start : i ≤ a)
    (finish : j ≤ b) (t) (time : t ≤ D.n) : G i j t ≤ G a b t := by
  have valid := (g.path l).min (g.path r) start finish
  suffices Clears D G i j (fun t => min (G i j t) (G a b t)) by
    have := g.least l valid this t time; omega
  intro u v c small low z stop
  have := g.earlier l u v c small low z stop
  have := g.earlier r u v c (by omega) (by omega) z stop; dsimp only; omega

end Pinwheel.Collective.Planar
