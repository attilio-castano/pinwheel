import Pinwheel.Collective.RectangleCollapse

/-! One positive group needs long rows no matter how many listeners are installed. -/
namespace Pinwheel.Collective.Rectangle

open Layers (cube member unique)
variable {n m k p : Nat} {x y z : Label} {ls : List (List Box)} {l : List Box}
variable {g : List Label} {r : Box} {i j : Nat}
open Listen (bits)
open Checkpoint (Test row)
variable {fs : List (Label → Bool)} {f h : Label → Bool} {vs : List Test} {v : Test}

theorem Wired.noUnit (s : Wired n fs l)
    (z : ∀ y : Label, y.length = n → ∃ x : Label, x.length = n ∧ active l x y = false) :
    Supported n fs.dropLast l := by
  intro r v y b a
  rcases (s r v).union with u|u
  · obtain ⟨x,p,t⟩ := z y b
    have h : active l x y = true := List.any_eq_true.mpr ⟨r,v,by simp [Box.holds,u x p,a]⟩
    simp [t] at h
  exact u

theorem oneWidth (s : Wired n fs l) (e : Correct n [l]) : 2^n-1 ≤ fs.length-1 := by
  have h := s.noUnit fun y b => ⟨List.replicate n false,List.length_replicate,
    (single e List.length_replicate b).trans dotZero⟩
  have u : Correct n [collapse n fs.dropLast l] := by
    intro x y a b
    simp only [read,compressed h a b,single e a b,Bool.xor_false]
  simpa [collapse] using oneGroup u

theorem diffWidth (s : Wired n fs l) (e : Differs n l) :
    2^n ≤ (Layers.layer (fs.length-1)).length := by
  have h := s.noUnit fun y b => ⟨y,b,by simp [e _ _ b b]⟩
  have u : Differs n (collapse n fs.dropLast l) :=
    fun x y a b => (compressed h a b).trans (e x y a b)
  simpa [collapse] using together u

end Pinwheel.Collective.Rectangle
