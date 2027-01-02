import Pinwheel.Collective.RectangleInstall

/-! Two active publishers can choose any pair of labels independently on the same panel. -/
namespace Pinwheel.Collective.Rectangle

open Standings (Field Member Column)
variable {j k n : Nat} {ls : List (List Box)} {l : List Box} {x y : Label}
variable {i : Port}
open Listen (bits)
variable {lhs rhs : List (Label → Bool)} {d : Nat}
  {u w : Port → List Checkpoint.Test}

def transmit (b c : Bool) : Field Port
  | .high => b
  | .low => c
  | _ => false

def publish (lhs rhs : List (Label → Bool)) (x y : Label) :=
  (bits (firstCode lhs) x).zipWith transmit (bits (secondCode rhs) y)

def data (lhs rhs : List (Label → Bool)) (x y : Label) :=
  Standings.mark Standings.always (publish lhs rhs x y)

theorem publications {bs cs : List Bool} (e : bs.length = cs.length) :
    bits (bs.zipWith transmit cs) .high = bs ∧ bits (bs.zipWith transmit cs) .low = cs := by
  induction bs generalizing cs
  · cases cs <;> simp [bits] at e ⊢
  rename_i b bs ih
  cases cs
  · simp at e
  rename_i c cs
  obtain ⟨q,t⟩ := ih (Nat.succ.inj e)
  exact ⟨congrArg (List.cons b) q,congrArg (List.cons c) t⟩

theorem publishLength (h : lhs.length = rhs.length) :
    (publish lhs rhs x y).length = lhs.length+1 := by
  simp [publish,bits,firstCode,secondCode,h]

theorem provided (h : lhs.length = rhs.length) :
    addresses (wiring ls) sender Standings.always (Standings.label (publish lhs rhs x y))
      (key (firstCode lhs) x) (key (secondCode rhs) y) := by
  have e : (bits (firstCode lhs) x).length = (bits (secondCode rhs) y).length := by
    simp [bits,firstCode,secondCode,h]
  obtain ⟨m,n⟩ := publications e
  have a : Standings.label (publish lhs rhs x y) .high = key (firstCode lhs) x :=
    congrArg Radix.value m
  have b : Standings.label (publish lhs rhs x y) .low = key (secondCode rhs) y :=
    congrArg Radix.value n
  refine ⟨⟨.high,⟨by simp [wiring],rfl⟩,rfl,a⟩,⟨.low,⟨by simp [wiring],rfl⟩,rfl,b⟩,?_⟩
  rintro i ⟨_,s⟩ _
  cases i <;> simp [sender,a,b] at s ⊢

end Pinwheel.Collective.Rectangle
