import Pinwheel.Collective.RoundsObserve

/-! Any price unit left in a transcript can change the sum of maxima by one. -/
namespace Pinwheel.Collective.Rounds

variable {m q n r t i j k v b : Nat}
variable {c d e : Box} {a : Offers} {u x y : Row}

structure Top (m q : Nat) (a : Offers) (x : Row) : Prop where
  le : ∀ i, i < q → ∀ j, j < m → a i j ≤ x j
  tight : ∀ j, j < m → 0 < x j → ∃ i, i < q ∧ a i j = x j

def Adjacent (m q : Nat) (a a' : Offers) :=
  ∃ x y, Top m q a x ∧ Top m q a' y ∧ mass m x + 1 = mass m y

def Box.base (c : Box) : Offers := fun p => if p ∈ c.free then zero else c.bids p

theorem basis (c : Box) : c.fits m q r c.base := by
  intro i _
  by_cases hi : i ∈ c.free <;> simp [Box.base,Single,hi]

theorem Valid.base (ok : Valid m q n r c) : Top m q c.base c.floor := by
  constructor
  · intro i hi j hj
    by_cases free : i ∈ c.free
    · simp [Box.base,free,zero]
    simpa [Box.base,free] using ok.fixed i hi free j hj
  intro j hj pos
  obtain ⟨p,hp,old,eq⟩ := ok.peak j hj pos
  exact ⟨p,hp,by simp [Box.base,old,eq]⟩

theorem positive (h : 0 < t) : 1 ≤ span r t := by
  induction r
  · rw [span]; omega
  exact Nat.le_trans ‹1 ≤ span _ t› (span_turn _ _)

theorem fill (free : i ∈ c.free)
    (hj : j < m) (pos : 0 < c.price j) :
    c.fits m q r (set c.base i (unit j (c.floor j+1))) := by
  intro k hk
  by_cases ne : k ≠ i
  · rw [show set c.base i (unit j (c.floor j+1)) k = c.base k by simp [set,ne]]
    exact basis c k hk
  have eq : k=i := Classical.byContradiction ne
  subst k
  have h := positive (r := r) pos
  refine ⟨fun _ => Or.inr ⟨j,c.floor j+1,hj,?_,by simp [set]⟩,fun old => (old free).elim⟩
  unfold Box.cap
  omega

theorem Valid.raise (ok : Valid m q n r c) (free : i ∈ c.free) (j : Nat) :
    Top m q (set c.base i (unit j (c.floor j+1))) (set c.floor j (c.floor j+1)) := by
  constructor
  · intro k hk l hl
    have le := ok.base.le k hk l hl
    by_cases eq : k=i <;> by_cases atJ : l=j <;> simp [eq,atJ,set,unit,zero] at * <;> omega
  intro l hl pos
  by_cases eq : l=j
  · exact ⟨i,ok.limit _ free,by simp [set,eq,unit]⟩
  simp [set,eq] at pos
  obtain ⟨p,hp,locked,attain⟩ := ok.peak l hl pos
  have ne : p ≠ i := fun h => locked (h.symm ▸ free)
  exact ⟨p,hp,by simp [set,ne,eq,Box.base,locked,attain]⟩

theorem neighbors (ok : Valid m q n r c) (somebody : 0 < c.free.length)
    (left : 0 < mass m c.price) :
    ∃ a a', c.fits m q r a ∧ c.fits m q r a' ∧ Adjacent m q a a' := by
  obtain ⟨i,free⟩ := List.exists_mem_of_ne_nil c.free (by intro h; simp [h] at somebody)
  obtain ⟨j,hj,pos⟩ := mass_pos left
  refine ⟨_,_,basis c,fill free hj pos,_,_,ok.base,ok.raise free j,?_⟩
  have := mass_set c.floor hj (c.floor j+1)
  omega

end Pinwheel.Collective.Rounds
