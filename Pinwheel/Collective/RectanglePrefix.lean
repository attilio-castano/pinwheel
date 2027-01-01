import Pinwheel.Collective.RectangleInput

/-! A fixed high or low priority prefix offers no extra membership tests. -/
namespace Pinwheel.Collective.Rectangle

open Layers (cube member unique)
variable {n m k p : Nat} {x y z : Label} {ls : List (List Box)} {l : List Box}
variable {g : List Label} {r : Box} {i j : Nat}
open Listen (bits)
open Checkpoint (Test row)
variable {fs : List (Label → Bool)} {f h : Label → Bool} {vs : List Test} {v : Test}

theorem strip {b : Bool}
    (e : Eligible n ((fun _ => b)::(fs++[h])) f) : Eligible n (fs++[h]) f := by
  apply language.mpr
  rcases (language (fs:=(fun _ => b)::fs) (h:=h)).mp e with u|u
  · exact .inl u
  by_cases a : All n f
  · exact .inl a
  apply Or.inr
  intro x v w
  obtain ⟨p,t,d,k⟩ := u _ v w
  rcases List.mem_cons.mp t with rfl|t
  · exact (a fun y c => k y c d).elim
  exact ⟨p,t,d,k⟩

theorem Wired.stripPrefix {bs : List Bool}
    (e : Wired n ((bs.map fun b _ => b)++(fs++[h])) l) : Wired n (fs++[h]) l := by
  induction bs
  · exact e
  rename_i b bs ih
  apply ih
  intro r v
  have t := e r v
  rw [List.map_cons,List.cons_append,←List.append_assoc] at t
  rw [←List.append_assoc]
  exact strip t

end Pinwheel.Collective.Rectangle
