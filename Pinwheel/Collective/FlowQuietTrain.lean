import Pinwheel.Collective.FlowQuietCapacity

/-! Only the alternating question is needed for a tighter bound.
A steady train has one LOW and one HIGH interval per period.
The reply positions can be uneven and the train can slip relative
to a row. Coordinates start at the earliest table tick. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Capacity

def rise (line : Nat → Bool) (t : Nat) := line t = false ∧ line (t+1) = true

structure Train (line : Nat → Bool) (q : Nat) : Prop where
  positive : 0 < q
  periodic : ∀ t u, t%q = u%q → line t = line u
  spacing : ∀ i j, rise line i → rise line j → i < j → i+q ≤ j

structure Alternates (line : Nat → Bool) (p x y z : Nat) : Prop where
  order : 9 ≤ x ∧ x+9 ≤ y ∧ y+9 ≤ z ∧ z+7 ≤ p
  rows : ∀ j < 7,
    (∀ u < 9, line (j*p+u) = false) ∧
    (∀ u < 9, line (j*p+x+u) = true) ∧
    (∀ u < 9, line (j*p+y+u) = false) ∧
    (∀ u < 7, line (j*p+z+u) = true)

variable {p q x y z t u j : Nat} {line : Nat → Bool}

theorem edge (le : t ≤ u) (a : line t = false) (b : line u = true) :
    ∃ k, t ≤ k ∧ k < u ∧ rise line k := by
  obtain ⟨m,h⟩ := Line.least (P:=fun i => t ≤ i ∧ line i = true) (a:=u) ⟨le,b⟩
  have hi := h.first ⟨le,b⟩
  obtain ⟨⟨lo,yes⟩,prev⟩ := h
  have diff : m ≠ t := by rintro rfl; simp [a] at yes
  refine ⟨m-1,by omega,by omega,?_,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]⟩
  exact Bool.eq_false_iff.mpr fun o => prev _ (by omega : m-1<m) ⟨by omega,o⟩

theorem changes (a : Alternates line p x y z) (b : j < 7) :
    (∃ t, j*p+8 ≤ t ∧ t < j*p+x ∧ rise line t) ∧
    (∃ u, j*p+y+8 ≤ u ∧ u < j*p+z ∧ rise line u) := by
  obtain ⟨v,w,m,n⟩ := a.rows j b
  have order := a.order
  exact ⟨edge (by omega) (v 8 (by decide)) (w 0 (by decide)),
    edge (by omega) (m 8 (by decide)) (n 0 (by decide))⟩

theorem long (tr : Train line q) (a : Alternates line p x y z)
    (wake : 7*p+2 < 255) : 18 ≤ q := by
  have ord := a.order
  obtain ⟨zero,one,_⟩ := a.rows 0 (by decide)
  simp only [Nat.zero_mul,Nat.zero_add] at zero one
  have apart (t u : Nat) (m : t < 9) (n : u < 9) : t%q ≠ (x+u)%q := by
    intro same
    have eq := tr.periodic t (x+u) same
    simp [zero t m,one u n] at eq
  have pos := tr.positive
  by_cases small : q ≤ 9
  · exact False.elim (apart (x%q) 0 (by have := Nat.mod_lt x pos; omega) (by decide) (Nat.mod_mod x q))
  apply Nat.le_of_not_gt
  intro short
  apply apart (max x q-q) (max x q-x) (by omega) (by omega)
  rw [Nat.add_sub_of_le (Nat.le_max_left _ _)]
  exact (Nat.mod_eq_sub_mod (Nat.le_max_right x q)).symm

theorem count (tr : Train line q) (a : Alternates line p x y z) (n : j < 7) :
    ∃ t, j*p+y+8 ≤ t ∧ t < j*p+z ∧ rise line t ∧
       8 + (2*j+1)*q ≤ t := by
  obtain ⟨⟨s,l,h,r⟩,t,m,u,v⟩ := changes a n
  have order := a.order
  have b := tr.spacing s t r v (by omega)
  refine ⟨t,m,u,v,?_⟩
  induction j generalizing s t
  · simpa using Nat.le_trans (Nat.add_le_add_right l q) b
  rename_i j ih
  obtain ⟨⟨g,gl,gh,gr⟩,f,fl,fh,fr⟩ := changes (j:=j) a (by omega)
  have prev := ih (by omega) _ gl gh gr _ fl fh fr (tr.spacing g f gr fr (by omega))
  rw [Nat.succ_mul] at l
  have now := tr.spacing f s fr r (by omega)
  rw [show 2*(j+1)+1 = (2*j+1)+2 by omega,Nat.add_mul]
  omega

theorem forced (tr : Train line q) (a : Alternates line p x y z)
    (wake : 7*p+2 < 255) : p = 36 ∧ q = 18 := by
  obtain ⟨t,_,b,_,lo⟩ := count (j:=6) tr a (by decide)
  have q0 := long tr a wake
  have ord := a.order
  omega

theorem positions (tr : Train line q) (a : Alternates line p x y z)
    (wake : 7*p+2 < 255) : x = 9 ∧ y = 18 ∧ 27 ≤ z ∧ z ≤ 29 := by
  obtain ⟨rfl,rfl⟩ := forced tr a wake
  have ord := a.order
  obtain ⟨zero,one,two,_⟩ := a.rows 0 (by decide)
  simp only [Nat.zero_mul,Nat.zero_add] at zero one two
  have h : x = 9 := by
    apply Classical.byContradiction
    intro ne
    have c := one (18-x) (by omega)
    rw [Nat.add_sub_of_le (by omega : x ≤ 18),tr.periodic 18 0 (by decide),zero 0 (by decide)] at c
    contradiction
  subst x
  have m : y = 18 := by
    apply Classical.byContradiction
    intro ne
    have c := two (27-y) (by omega)
    rw [Nat.add_sub_of_le (by omega : y ≤ 27),tr.periodic 27 9 (by decide),one 0 (by decide)] at c
    contradiction
  omega

/-- Mask 1010 must accept every admissible displacement,
independently of the job and without changing the line. -/
def aligned (s : Layout 3 p) (line : Nat → Bool) :=
  ∀ j < 7, ∀ i ≤ 3, ∀ t, possible 2 3 i (s.offset i) t →
    line (j*p+t) = Nat.testBit 10 i

variable (s : Layout 3 p)

theorem across (ok : aligned s line) :
    Alternates line p (s.offset 1) (s.offset 2) (s.offset 3) := by
  have d := ok 0 (by decide) 3 (by decide)
  simp only [Nat.zero_mul,Nat.zero_add,window] at d
  have gap (i : Nat) (h : i < 3) : s.offset i + 9 ≤ s.offset (i+1) := by
    have left := ok 0 (by decide) i (by omega)
    have right := ok 0 (by decide) (i+1) h
    have flip : Nat.testBit 10 i ≠ Nat.testBit 10 (i+1) := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl|rfl|rfl <;> decide
    apply Nat.le_of_not_gt
    intro near
    have h0 := left _ (window.mpr ⟨s.next i (by omega),by simpa [span,Nat.ne_of_lt h] using near⟩)
    have h1 := right _ (window.mpr ⟨Nat.le_refl _, by unfold span; omega⟩)
    exact flip (h0.symm.trans h1)
  have first := ok 1 (by decide) 0 (by decide) 0 (window.mpr (by rw [s.start]; unfold During span; decide))
  have end0 := s.next 3 (by decide)
  rw [s.wrap] at end0
  have wrap : s.offset 3 + 7 ≤ p := by
    apply Nat.le_of_not_gt
    intro h
    have last := d p ⟨end0,h⟩
    rw [Nat.one_mul,Nat.add_zero] at first
    exact (by decide : Nat.testBit 10 3 ≠ Nat.testBit 10 0) (last.symm.trans first)
  refine ⟨⟨by simpa [s.start] using gap 0 (by decide),gap 1 (by decide),gap 2 (by decide),wrap⟩,?_⟩
  intro j m
  refine ⟨?_,?_,?_,?_⟩
  · intro u e
    have eq := ok j m 0 (by decide) (s.offset 0+u) (window.mpr ⟨by omega,by simp [span] <;> omega⟩)
    simpa only [Nat.add_assoc,s.start,Nat.zero_add, show Nat.testBit 10 0 = false by decide] using eq
  · intro u e
    have eq := ok j m 1 (by decide) (s.offset 1+u) (window.mpr ⟨by omega,by simp [span] <;> omega⟩)
    simpa only [Nat.add_assoc,show Nat.testBit 10 1 = true by decide] using eq
  · intro u e
    have eq := ok j m 2 (by decide) (s.offset 2+u) (window.mpr ⟨by omega,by simp [span] <;> omega⟩)
    simpa only [Nat.add_assoc,show Nat.testBit 10 2 = false by decide] using eq
  intro u e
  have eq := ok j m 3 (by decide) (s.offset 3+u) (window.mpr ⟨by omega,by simp [span] <;> omega⟩)
  simpa only [Nat.add_assoc,show Nat.testBit 10 3 = true by decide] using eq

theorem geometry (tr : Train line q) (ok : aligned s line)
    (wake : 7*p+2 < 255) :
    p = 36 ∧ q = 18 ∧ s.offset 1 = 9 ∧ s.offset 2 = 18 ∧
      27 ≤ s.offset 3 ∧ s.offset 3 ≤ 29 := by
  have row := across s ok
  have c := forced tr row wake
  exact ⟨c.1,c.2,positions tr row wake⟩

end Capacity

end Pinwheel.Collective.Flow.Quiet
