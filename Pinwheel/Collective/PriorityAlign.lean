import Pinwheel.Collective.PriorityOrder

/-! Before a split both classes compare. In tied classes they start reading flags together. -/
namespace Pinwheel.Collective.Priority

open Inhibit Election Alphabet Radix

variable {ι : Type} {g : Group ι} {s : States ι} {i j : ι}
  {n w k t x y z l b : Nat} {r : Nat → Nat}
  {p : ι → Entry}

theorem same (eq : (p i).rank = (p j).rank) (r : Nat → Nat) (w : Nat) :
    Aligned i j (code r p w) := by
  induction w
  · trivial
  · rename_i w ih
    change Aligned i j (slot r p (0+w) :: code r p w)
    simp [Aligned,slot,eq,ih]

theorem across (lt : (p i).rank < (p j).rank) (s : Split (base r (p i).rank) (base r (p j).rank) k)
    (hi : k < w) : Aligned i j (code r p w) := by
  have b := s.both (disjoint r lt) (Alphabet.aligned r _)
  induction w
  · omega
  rename_i w ih
  change Aligned i j (slot r p (0+w) :: code r p w)
  have a : ¬ w < r (p i).rank := by omega
  have z : ¬ w < r (p j).rank := by omega
  simp [Aligned,slot,a,z]
  intro e
  apply ih
  have := s.bits
  by_cases h : k = w
  · subst w; simp_all
  · omega

theorem mirror {xs : List (Round ι)} (h : Aligned i j xs) : Aligned j i xs := by
  induction xs
  · trivial
  rename_i c xs ih
  refine ⟨h.1.symm,?_,?_⟩
  · exact fun e => (h.2.1 (h.1.trans e)).symm
  · exact fun e => ih (h.2.2 e.symm)

theorem valid (inside : Inside p g n) (lim : used r n ≤ 2^w) :
    Valid g s (code r p w) := by
  intro i hi _ j hj _
  rcases Nat.lt_trichotomy (p i).rank (p j).rank with lt|eq|gt
  · obtain ⟨_,e,f⟩ := level (before r lt) (small hj inside lim)
    exact across lt f e
  · exact same eq r w
  · obtain ⟨_,e,f⟩ := level (before r gt) (small hi inside lim)
    exact mirror (across gt f e)

theorem persist {xs : List (Round ι)} {z : States ι}
    (a : Agree g s z) (h : Active g z) (v : Valid g z xs)
    (hi : i ∈ g) (kept : Live (run g z (keys xs)).finish i) :
    Anchor.Stays g i s (xs.map packet) := by
  induction xs generalizing s z
  · exact (a.live hi).mpr kept
  · rename_i c xs ih
    have first := ((tied h hi).mp kept).1
    exact ⟨(a.live hi).mpr first,ih (a.step h v) (h.step c.key) (v.tail h) kept⟩

theorem remain (a : Top p g i) (inside : Inside p g n) (lim : used r n ≤ 2^w) (hj : j ∈ g) :
    Anchor.Stays g j initial ((code r p w).map packet) ↔ (p j).rank = (p i).rank := by
  have le : used r n ≤ 2^(0+w) := by simpa using lim
  have v := valid (s:=initial) inside lim
  have h : Active g initial := ⟨i,a.1,rfl⟩
  have e : score (keys (code r p w)) j = best g initial (keys (code r p w)) ↔
      (p j).rank = (p i).rank := field_only a inside le (Nat.zero_le _) hj
  constructor
  · intro t
    exact e.mp (((survivors h v hj).mp t.finish).2)
  · intro t
    exact persist (Election.aligned _ _) h v hj ((tied h hj).mpr ⟨rfl,e.mpr t⟩)

end Pinwheel.Collective.Priority
