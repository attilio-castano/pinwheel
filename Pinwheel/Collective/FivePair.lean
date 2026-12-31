import Pinwheel.Collective.FiveLanguage

/-! Five variable symbol positions suffice. The other 32 are
constant. All five states return on every input, in different orders. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback Feedback.Index
open Feedback.Rate (wide total along)

variable {n : Nat} {a b c x y z : SetOf n} {f : SetOf n → Bool}
variable {u v w : Word n} {l h d : Nat}

def pattern {α : Type} (l h a b : α) : List α :=
  [l,l,l,a,l,l,l,a,l,l,l,a,l,l,l,h,b,l,
   b,h,l,l,l,h,l,l,l,h,l,l,l,h,h,l,h,h,h]

def masks (x y : SetOf n) : Word n := pattern (const true) (const false) (gate x) (gate y)

theorem encoded (a b x : SetOf n) :
    send (masks a b) x = pattern false true (!outside a x) (!outside b x) := by
  rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem lookup (p q : Bool) :
    (action (pattern false true (!p) (!q)) wide).Perm wide ∧
    total true wide (pattern false true (!p) (!q)) = if p && q then 60 else 59 := by
  cases p <;> cases q <;> decide +kernel

theorem pair (a b : SetOf n) :
    Decides (masks a b) (fun x => outside a x && outside b x) 59 60 := by
  constructor
  · intro x
    rw [encoded]
    exact (lookup _ _).1
  intro x
  rw [price,encoded]
  exact (lookup _ _).2

theorem twoEnough (p : Two f) (d : Nat) : Premium f d := by
  obtain ⟨a,b,e⟩ := p
  obtain ⟨w,h⟩ := (pair a b).scale d
  rw [funext e]
  exact ⟨w,59*d,by rwa [show 59*d+d = 60*d by omega]⟩

end Pinwheel.Collective.Five
