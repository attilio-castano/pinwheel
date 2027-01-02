import Pinwheel.Collective.BlocksLift

/-! Lift an arbitrary trace, and put one clock refinement inside another. Keep the two digits separate. -/
namespace Pinwheel.Collective.Blocks

open Cycle

variable {p d q i j k m n r s t : Nat} {u v w : List Bool} {b : Bool}
variable {x y z : List Bool} {F G : Nat → Nat → Nat}

inductive Packed (p j : Nat) : List Bool → List Bool → Prop
  | nil : Packed p j [] []
  | cons {b : Bool} {u v x : List Bool} :
      Shape p j b u → Packed p j v x → Packed p j (u++v) (b::x)

theorem Packed.prog (l : Packed p j u x) (pos : 0 < d) :
    ∃ F, Correct p j d u x F := by
  induction l
  · exact ⟨_,ident ..⟩
  rename_i one _ ih
  obtain ⟨F,ok⟩ := ih
  exact ⟨_,(one.single pos).seq ok⟩

theorem Packed.lift (l : Packed p j u x) (pos : 0 < d) (q : Nat) (hi : r ≤ j) :
    hits (p*d) (p*q+r) u = hits d q x ∧
    ∃ s, s ≤ j ∧ act (p*d) u (p*q+r) = p*act d x q + s := by
  obtain ⟨_,ok⟩ := l.prog pos
  obtain ⟨bound,c,a⟩ := ok.2 q r hi
  exact ⟨c,_,bound,a⟩

theorem Packed.width (l : Packed p j u x) : u.length = p*x.length := by
  obtain ⟨_,ok⟩ := l.prog (Nat.one_pos)
  exact ok.1

theorem Packed.seq (l : Packed p j u x) (h : Packed p j v y) :
    Packed p j (u++v) (x++y) := by
  induction l
  · exact h
  rename_i one _ ih
  rw [List.append_assoc]
  exact .cons one ih

theorem Correct.stack (outer : Correct p j (k*d) v u G)
    (inner : Correct k i d u x F) (q : Nat) (lo : r ≤ i) (hi : s ≤ j) :
    v.length = p*k*x.length ∧
    hits (p*k*d) (p*(k*q+r)+s) v = hits d q x ∧
    act (p*k*d) v (p*(k*q+r)+s) =
      p*(k*act d x q+F q r) + G (k*q+r) s ∧ F q r ≤ i ∧ G (k*q+r) s ≤ j := by
  obtain ⟨ir,ic,ia⟩ := inner.2 q r lo
  obtain ⟨or',oc,oa⟩ := outer.2 (k*q+r) s hi
  rw [Nat.mul_assoc p k d,outer.1,inner.1,Nat.mul_assoc,oc,ic,oa,ia]
  exact ⟨rfl,rfl,rfl,ir,or'⟩

end Pinwheel.Collective.Blocks
