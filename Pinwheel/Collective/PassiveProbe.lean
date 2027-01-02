import Pinwheel.Collective.PassivePosition

/-! To resolve a conjunction, take a single violating literal if
one exists. With two inverted lines the second such resolution
is necessary only on a hit. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}
variable {z y : Panel p q} {a' : Fin q} {b : Bool} {m : Nat}
variable {s r l : Position p q}

def Settles (s : Position p q) (u : Trial p q) (v : Prop) (m : Nat) :=
  ∃ r, Move s r m ∧ ∀ z, Has r z → (u z ↔ v)

def Expense (u : Trial p q) (b : Bool) :=
  ∀ s, Settles s u False 1 ∨ Settles s u True (if b then 2 else 1)

theorem forceMiss (yes : Has s z) (bad : ¬land c z) :
    ∃ r, Move s r 1 ∧ ∀ y, Has r y → ¬land c y := by
  obtain ⟨i,no⟩ := not_forall.mp bad
  obtain ⟨j,no⟩ := not_forall.mp no
  obtain ⟨b,no⟩ := not_forall.mp no
  obtain ⟨r,move,lit⟩ := yes.keep i j b
  refine ⟨r,move,?_⟩
  intro y next all
  apply no
  rw [←lit y next]
  exact all i j b

theorem resolve (s : Position p q) (c : Pattern p q) :
    (∀ z, Has s z → land c z) ∨ (∃ r, Move s r 1 ∧ ∀ y, Has r y → ¬land c y) := by
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨z,bad⟩ := not_forall.mp no
  obtain ⟨yes,miss⟩ := not_imp.mp bad
  exact forceMiss yes miss

theorem High.expense (test : High u) (b : Bool) : Expense u b := by
  obtain ⟨c,rfl⟩ := test
  intro s
  rcases resolve s c with yes|⟨r,move,no⟩
  · exact Or.inr ⟨s,Move.refl _ _,fun z h => iff_true_intro (yes z h)⟩
  exact Or.inl ⟨r,move,fun z h => iff_false_intro (no z h)⟩

theorem Allowed.expense (test : Allowed u) : Expense u true := by
  cases test
  · rename_i c; exact High.expense ⟨c,rfl⟩ true
  · rename_i c d
    intro s
    rcases resolve s c with all|⟨r,move,no⟩
    · rcases resolve s d with both|⟨r,move,no⟩
      · exact Or.inl ⟨s,Move.refl _ _,fun z h => iff_false_intro fun on => on.2 (both z h)⟩
      exact Or.inr ⟨r,move.more (by decide),fun z h => iff_true_intro ⟨all z (move.keep z h),no z h⟩⟩
    exact Or.inl ⟨r,move,fun z h => iff_false_intro fun yes => no z h yes.1⟩
  rename_i c d
  intro s
  rcases resolve s c with all|⟨r,move,no⟩
  · exact Or.inl ⟨s,Move.refl _ _,fun z h => iff_false_intro fun on => on.1 (all z h)⟩
  rcases resolve r d with both|⟨l,next,off⟩
  · exact Or.inl ⟨r,move,fun z h => iff_false_intro fun on => on.2 (both z h)⟩
  exact Or.inr ⟨l,move.add next,fun z h => iff_true_intro ⟨no z (next.keep z h),off z h⟩⟩

end Pinwheel.Collective.Passive
