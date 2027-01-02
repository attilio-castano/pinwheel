import Pinwheel.Collective.ColorsRows
import Pinwheel.Collective.RetryAlphabet

/-! Pass flags commute with combining the requests of any two senders. -/
namespace Pinwheel.Collective.Colors

open Feedback (Below)

variable {n k : Nat} {u v : List Bool} {x y : SetOf n}

abbrev Flag (n : Nat) :=
  {f : SetOf n → Bool // ∀ x y, f (unite x y) = (f x || f y)}

abbrev Word (n : Nat) := List (Flag n)

def read (w : Word n) (x : SetOf n) := w.map fun b => b.val x

def const (b : Bool) : Flag n := ⟨fun _ => b,by simp⟩

def literal (i : Fin n) : Flag n := ⟨fun x => x i,fun _ _ => rfl⟩

def fixed (n : Nat) (u : List Bool) : Word n := u.map const

def gate (x : SetOf n) : Flag n := ⟨outside x,atUnion x⟩

def toggle (g : Flag n) (a b : Bool) : Flag n :=
  if a then const true else if b then g else const false

def pick (g : Flag n) (u v : List Bool) : Word n := u.zipWith (toggle g) v

variable {w t : Word n}

@[simp] theorem width (w : Word n) (x : SetOf n) : (read w x).length = w.length := by
  simp [read]

@[simp] theorem seq (w t : Word n) (x : SetOf n) : read (w++t) x = read w x ++ read t x := by
  simp [read]

@[simp] theorem fixed_read (u : List Bool) (x : SetOf n) : read (fixed n u) x = u := by
  simp [read, fixed, List.map_map,Function.comp_def, const]

theorem gather (w : Word n) (x y : SetOf n) :
    read w (unite x y) = (read w x).zipWith (· || ·) (read w y) := by
  induction w
  · rfl
  rename_i g w ih
  simp only [read,List.map_cons,List.zipWith_cons_cons,g.property,List.cons.injEq]
  exact ⟨trivial,ih⟩

theorem selected (less : Below u v) (g : Flag n) (x : SetOf n) :
    read (pick g u v) x = if g.val x then v else u := by
  induction u generalizing v
  · obtain rfl := List.eq_nil_of_length_eq_zero less.1.symm
    simp [read,pick]
  rename_i a u ih
  cases v
  · have := less.1
    simp at this
  rename_i b v
  obtain ⟨ab,t⟩ := less.tails
  change (toggle g a b).val x :: read (pick g u v) x = _
  rw [ih t]
  cases a <;> cases b <;> cases h : g.val x <;> simp_all [toggle,const]

theorem onRow (less : Below u v) (x : SetOf n) :
    read (pick (gate x) u v) x = u := by
  rw [selected less]
  simp [gate,atRow]

theorem later (less : Below u v) (h : More x y) :
    read (pick (gate x) u v) y = v := by
  rw [selected less]
  simp [gate,catches.mpr h]

end Pinwheel.Collective.Colors
