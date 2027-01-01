import Pinwheel.Collective.SubscriptionChoice

/-! Choose an alternate locally. The private call does not depend on
the choice. A shared call can ask for those who opted in. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool}
  {rs : List (Row n)} {o : Row n} {v i j : Fin n}
  {mask : Option (List Bool)} {bs : List Bool} {home backup showAt : Fin n → Name} {onAir : Fin n → Bool}

def channel (home backup : Fin n → Name) (onAir : Fin n → Bool) :=
  fun i => if onAir i then backup i else home i

def program (u r : Nat) (home backup : Fin n → Name)
    (onAir : Fin n → Bool) (showAt : Fin n → Name) :=
  dial u r home (channel home backup onAir) showAt

structure Book (u r : Nat) (home backup : Fin n → Name) : Prop where
  single : Separated home
  neighbors : ∀ i, One u r (home i) (backup i)
  compatible : ∀ i j, below (backup i) (home j) → i = j

theorem Book.well (h : Book u r home backup) :
    One u r (home i) (channel home backup onAir i) := by
  unfold channel
  split
  · exact h.neighbors i
  exact ⟨(h.neighbors i).1,.inl rfl⟩

theorem Book.two (h : Book u r home backup) (p : possible (grid u r) (showAt j)) :
    heard (program u r home backup onAir showAt) i j ↔
      below (home i) (showAt j) ∨ (onAir i = true ∧ below (backup i) (showAt j)) := by
  rw [program,(h.well (i:=i)).receive p]
  cases e : onAir i <;> simp [channel,e]

theorem Book.dial_one (h : Book u r home backup) (onAir : Fin n → Bool) :
    Isolates (program u r home backup onAir home) := by
  intro i j
  rw [h.two (h.neighbors j).1]
  constructor
  · rintro (m|⟨_,m⟩)
    · exact h.single _ _ m
    exact h.compatible _ _ m
  rintro rfl
  exact .inl (Stars.refl _)

theorem Book.dial_group (h : Book u r home backup) (p : possible (grid u r) y)
    (e : ∀ i, ¬below (home i) y) :
    heard (program u r home backup onAir (fun _ => y)) i j ↔
    onAir i = true ∧ below (backup i) y := by
  rw [h.two (showAt:=fun _ => y) p,or_iff_right (e i)]

theorem Book.option (h : Book u r home backup) :
    Flexible (program u r home backup onAir showAt) i ↔
    onAir i = true ∧ backup i ≠ home i := by
  rw [program,(h.well (i:=i)).variable_test]
  cases e : onAir i <;> simp [channel,e,ne_comm]

theorem form (labels : Labels (grid u r) k home) (near : ∀ i, One u r (home i) (backup i))
    (unused : ∀ i j, backup i = home j → i = j) : Book u r home backup := by
  refine ⟨labels.unique,near,?_⟩
  intro i j e
  apply unused
  apply (weight e).2
  exact ((near i).valid.2.trans (labels.2.1 i)).trans (labels.2.1 j).symm

end Pinwheel.Collective.Subscription
