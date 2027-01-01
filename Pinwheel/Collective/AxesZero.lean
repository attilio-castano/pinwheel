import Pinwheel.Collective.AxesBound

/-! Keep one shared flag for all missing blocks. Never ask which one was missing. -/
namespace Pinwheel.Collective.Axes

open Rectangle (Label Box Board dot sum size mass whole matrix votes hits active Correct)
variable {n d e : Nat} {x z y u v : Label} {l : List Box} {r q : Box}
open Rectangle (collapse Supported Wired)
open Coincidence (Banks hit Coded)
variable {fs : List (Label → Bool)} {b : Banks}
open Layers (cube member)
open Rectangle (Spans)
open Coincidence (Filters Enough)
variable {g : Label → Label} {t : Label → Bool}

def first (d : Nat) (x : Label) := x.take d
def second (d : Nat) (x : Label) := x.drop d

def empty (d e : Nat) (x : Label) :=
  first d x == zero d || second d x == zero e

def nonzero (n : Nat) := (cube n).erase (zero n)

def columns (n : Nat) (g : Label → Label) :=
  (nonzero n).map fun u x => g x == u

def alphabet (d e : Nat) :=
  empty d e :: (columns d (first d) ++ columns e (second d))

def pos (g : Label → Label) (u : Label) : Box :=
  ⟨fun x => g x == u,fun y => dot u (g y)⟩

def neg (g : Label → Label) (t : Label → Bool) (u : Label) : Box :=
  ⟨fun x => g x == u || t x,fun y => !dot u (g y) || t y⟩

def odd (n : Nat) (g : Label → Label) := (nonzero n).map (pos g)

def even (n : Nat) (g : Label → Label) (t : Label → Bool) := (nonzero n).map (neg g t)

theorem kept : x ∈ nonzero n ↔ x.length = n ∧ x ≠ zero n := by
  by_cases h : x = zero n
  · subst x
    simp [nonzero,(Layers.unique n).not_mem_erase]
  simp [nonzero,List.mem_erase_of_ne h,member,h]

theorem length : (nonzero n).length = 2^n-1 := by
  rw [nonzero,List.length_erase_of_mem (member.mpr zeros),Rectangle.card]

theorem dimensions (a : x.length = d+e) :
    (first d x).length = d ∧ (second d x).length = e := by
  simp [first,second,a]

theorem alphabetSize : (alphabet d e).length = 2^d+2^e-1 := by
  simp only [alphabet,List.length_cons,List.length_append,columns,List.length_map,length]
  have i : 0 < 2^d := Nat.pow_pos (by decide)
  have j : 0 < 2^e := Nat.pow_pos (by decide)
  omega

end Pinwheel.Collective.Axes
