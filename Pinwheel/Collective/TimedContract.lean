import Pinwheel.Collective.TimedSplice

/-! A failed subprogram may advance, but only to a private range.
Distinguish the start of its intervals from its latest legal entry. -/
namespace Pinwheel.Collective.Timed

open Classical Skew
variable {a b c : Plan} {word : Line} {g h : Group} {v : Veto}
variable {s t u j i r k l d m q : Nat}
variable {lo base mid hi n w : Nat} {P Q : Prop}

def Inside (g : Group) (lo hi : Nat) :=
  ∀ v ∈ g, lo ≤ v.lo ∧ v.lo < v.hi ∧ v.hi ≤ hi

def Answers (a : Plan) (word : Line) (lo base w hi : Nat) (P : Prop) :=
  ∀ s, lo ≤ s → s ≤ base → ∃ j, Runs word a s j ∧ ((P ∧ j = hi) ∨ (¬P ∧ j ≤ base+w))

structure Correct (a : Plan) (word : Line) (lo base w hi : Nat) (P : Prop) : Prop where
  start : lo ≤ base
  room : base+w < hi
  bound : Inside a.sends lo hi
  flat : w = 0 → a.depth = 0 ∧ (¬P → ∀ j, free word a.sends j)
  works : Answers a word lo base w hi P

theorem Inside.ends (span : Inside g lo hi) (le : hi ≤ i) : free word g i := by
  intro v mem _
  exact Or.inr (Nat.le_trans (span _ mem).2.2 le)

theorem Inside.early (span : Inside g lo hi) (lt : i < lo) : free word g i := by
  intro v mem _
  exact Or.inl (Nat.lt_of_lt_of_le lt (span _ mem).1)

theorem Inside.grow (span : Inside g lo hi) (l : s ≤ lo) (r : hi ≤ t) :
    Inside g s t := by
  intro v mem
  obtain ⟨a,b,c⟩ := span v mem
  exact ⟨by omega,b,by omega⟩

theorem Inside.append (x : Inside g lo hi) (y : Inside h lo hi) :
    Inside (g++h) lo hi := by
  intro v mem
  exact (List.mem_append.mp mem).elim (x _) (y _)

theorem fixed (clear : free word a.sends i) : Runs word a i i := by
  induction a
  · exact .one ⟨Nat.le_refl _,clear,fun _ l r => False.elim (by omega)⟩
  rename_i g a ih
  obtain ⟨here,rest⟩ := clear_both.mp clear
  exact .next ⟨Nat.le_refl _,here,fun _ l r => False.elim (by omega)⟩ (ih rest)

theorem single (word : Line) (n : Nat) (l : lo ≤ base) (r : base < hi) :
    Correct (.one [⟨n,lo,hi⟩]) word lo base 0 hi (word n) := by
  refine ⟨l,r,?_,?_,?_⟩
  · simp [Inside,Plan.sends]
    omega
  · exact fun _ => ⟨rfl,fun no j => by simp [free,Veto.free,Plan.sends,no]⟩
  intro s a b
  by_cases yes : word n
  · refine ⟨hi,.one ⟨by omega,?_,?_⟩,.inl ⟨yes,rfl⟩⟩
    · simp [free,Veto.free]
    intro i x y
    simp [free,Veto.free,yes]
    omega
  exact ⟨s,fixed (by simp [free,Veto.free,Plan.sends,yes]),.inr ⟨yes,b⟩⟩

end Pinwheel.Collective.Timed
