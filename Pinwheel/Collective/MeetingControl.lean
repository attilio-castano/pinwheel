import Pinwheel.Collective.MeetingRead

/-! A physical arrangement with bridges in both directions. Each owner
compiles alone. The only joint operation on controls is pointwise meet. -/
namespace Pinwheel.Collective.Meeting

open Crossing
open Classical

variable {m n t f j k i a b h l d r s : Nat}
variable {I : Type}
open Crossing.Layers

structure Control (I : Type) where
  a : Prop
  b : Prop
  ab : I → Prop
  ba : I → Prop

def Control.flip (c : Control I) : Control I := ⟨c.b,c.a,c.ba,c.ab⟩

def Control.meet (x y : Control I) : Control I :=
  ⟨x.a ∧ y.a,x.b ∧ y.b,fun i => x.ab i ∧ y.ab i,fun i => x.ba i ∧ y.ba i⟩

namespace Layout

def step (g : Layout m n I) (r : Rail m n) (c : Control I) : Rail m n :=
  ⟨fun u => (c.a ∧ r.a (addr 1 u)) ∨ ∃ i, g.a i = addr 1 u ∧ c.ba i ∧ r.b (g.b i),
   fun v => (c.b ∧ r.b (addr 1 v)) ∨ ∃ i, g.b i = addr 1 v ∧ c.ab i ∧ r.a (g.a i)⟩

def program (g : Layout m n I) (f h : Nat) (x : Table m n) (j : Nat) : Control I :=
  ⟨j+1 < h,True,g.emit f x j,fun _ => False⟩

def schedule (g : Layout m n I) (f h : Nat) (x : Table m n) (d : Nat) :=
  (List.range d).map (g.program f h x)

def exec (g : Layout m n I) (r : Rail m n) (p q : List (Control I)) :=
  (List.zipWith Control.meet p q).foldl g.step r

variable {g : Layout m n I} {r : Rail m n} {u : Set m} {x y : Table m n}
variable {p q v w : List (Control I)}

theorem exec.append (same : p.length = q.length) :
    g.exec r (p++v) (q++w) = g.exec (g.exec r p q) v w := by
  rw [exec,List.zipWith_append same,List.foldl_append]; rfl

theorem exec.reverse (g : Layout m n I) (r : Rail m n) (p q : List (Control I)) :
    g.exec r (p.map Control.flip) (q.map Control.flip) = (g.flip.exec r.flip p q).flip := by
  induction p generalizing r q
  · rfl
  rename_i x p ih; cases q
  · rfl
  rename_i y q; exact ih (g.step r (x.flip.meet y.flip)) q

theorem step.meet (g : Layout m n I) (r : Rail m n) (f h j) (x y : Table m n) :
    g.step r ((g.program f h x j).meet (g.program f h y j)) =
      g.turn (j+1 < h) (fun i => g.emit f x j i ∧ g.emit f y j i) r := by
  simp [step,program,Control.meet,turn]

theorem schedule.length (g : Layout m n I) (f h d : Nat) (x : Table m n) :
    (g.schedule f h x d).length = d := by
  simp [schedule]

theorem schedule.succ (g : Layout m n I) (f h d : Nat) (x : Table m n) :
    g.schedule f h x (d+1) = g.schedule f h x d ++ [g.program f h x d] := by
  simp [schedule,List.range_succ]

theorem run (g : Layout m n I) (r : Rail m n) (f h d : Nat) (x y : Table m n) :
    g.exec r (g.schedule f h x d) (g.schedule f h y d) = g.drive f h x y r d := by
  induction d
  · rfl
  rename_i d ih; rw [schedule.succ,schedule.succ,exec.append (by rw [schedule.length,schedule.length]),ih,drive]
  exact step.meet _ _ _ _ _ _ _

end Layout

end Pinwheel.Collective.Meeting
