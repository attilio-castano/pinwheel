import Pinwheel.Collective.RoundsBox

/-! Spending at most one unit keeps every coordinate inside its old range. -/
namespace Pinwheel.Collective.Rounds

variable {m q n r t i j k v b : Nat}
variable {c d e : Box} {a : Offers} {u x y : Row}

structure Shift (m r : Nat) (c : Box) (u x y : Row) : Prop where
  next : ∀ j, j < m → x j = max (c.floor j) (u j)
  narrow : ∀ j, j < m → x j + span (r+1) (y j) ≤ c.cap (r+1) j
  pay : mass m c.price ≤ mass m y + 1

theorem charge (lo : v ≤ k + span r t) : max k v + span (r+1) (t-1) ≤ k + span (r+1) t := by
  have := span_dec r t
  omega

theorem moving (one : Single m (c.cap r) u) : ∃ x y, Shift m r c u x y := by
  rcases one with eq|⟨j,v,hj,cap,eq⟩
  · subst u
    exact ⟨c.floor,c.price,fun j _ => by simp [zero],fun j _ => Nat.le_refl _,by omega⟩
  subst u
  refine ⟨fun k => max (c.floor k) (unit j v k),set c.price j (c.price j-1),fun k _ => rfl,?_,?_⟩
  · intro k _
    by_cases h : k=j
    · simpa [h,set,unit,Box.cap] using charge (r := r) (t := c.price j) (k := c.floor j) cap
    simp [unit,set,h,zero,Box.cap]
  have := mass_set c.price hj (c.price j-1)
  omega

theorem Shift.peak (h : Shift m r c u x y) (hj : j < m) : c.floor j ≤ x j ∧ u j ≤ x j := by
  rw [h.next j hj]
  exact ⟨Nat.le_max_left _ _,Nat.le_max_right _ _⟩

def Box.lock (c : Box) (i : Nat) (u x y : Row) : Box :=
  ⟨c.free.erase i, set c.bids i u, x, y⟩

theorem kept (old : k ∉ c.free) (free : i ∈ c.free) :
    k ∉ (c.lock i u x y).free ∧ (c.lock i u x y).bids k = c.bids k := by
  have ne : k ≠ i := fun h => old (h.symm ▸ free)
  exact ⟨fun h => old (List.mem_of_mem_erase h),by simp [Box.lock,set,ne]⟩

theorem taken (ok : Valid m q n (r+1) c) :
    i ∉ (c.lock i u x y).free ∧ (c.lock i u x y).bids i = u := by
  exact ⟨ok.distinct.not_mem_erase,by simp [Box.lock,set]⟩

theorem also (ne : k ≠ i) (h : k ∉ (c.lock i u x y).free) : k ∉ c.free := by
  exact fun mem => h ((List.mem_erase_of_ne ne).mpr mem)

theorem Valid.lock (ok : Valid m q n (r+1) c) (free : i ∈ c.free)
    (move : Shift m r c u x y) : Valid m q n (r+1) (c.lock i u x y) := by
  refine ⟨ok.distinct.erase i, fun k hk => ok.limit k (List.mem_of_mem_erase hk),
    fun j hj => Nat.lt_of_le_of_lt (move.narrow j hj) (ok.cap j hj),?_,?_⟩
  · intro k hk old j hj
    by_cases eq : k=i
    · subst k
      rw [(taken ok).2]
      exact (move.peak hj).2
    have prior := also eq old
    rw [(kept prior free).2]
    exact Nat.le_trans (ok.fixed k hk prior j hj) (move.peak hj).1
  intro j hj more
  change 0 < x j at more
  by_cases le : c.floor j ≤ u j
  · exact ⟨i,ok.limit _ free,(taken ok).1,by rw [(taken ok).2]; exact
      (move.next j hj |>.trans (Nat.max_eq_right le)).symm⟩
  have equal := (move.next j hj).trans (Nat.max_eq_left (by omega))
  obtain ⟨p,hp,prior,top⟩ := ok.peak j hj (by omega)
  exact ⟨p,hp,(kept prior free).1,by rw [(kept prior free).2,top]; exact equal.symm⟩

theorem back (ok : Valid m q n (r+1) c) (free : i ∈ c.free)
    (move : Shift m r c u x y) (one : Single m (c.cap r) u)
    (after : (c.lock i u x y).fits m q (r+1) a) : c.fits m q (r+1) a := by
  intro k hk
  obtain ⟨stay,bid⟩ := after k hk
  constructor
  · intro old
    by_cases eq : k=i
    · subst k
      rw [bid (taken ok).1,(taken ok).2]
      exact one.mono (fun j _ => Nat.add_le_add_left (span_turn _ _) _)
    exact (stay ((List.mem_erase_of_ne eq).mpr old)).mono move.narrow
  intro old
  rw [bid (kept old free).1,(kept old free).2]

theorem lower (after : c.fits m q r a) : c.fits m q (r+1) a := by
  intro i hi
  obtain ⟨stay,bid⟩ := after i hi
  exact ⟨fun f => (stay f).mono (fun j _ => Nat.add_le_add_left (span_turn _ _) _),bid⟩

theorem Valid.lower (ok : Valid m q n (r+1) c) : Valid m q n r c := by
  refine ⟨ok.distinct,ok.limit,?_,ok.fixed,ok.peak⟩
  intro j hj
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (span_turn r _) _) (ok.cap j hj)

end Pinwheel.Collective.Rounds
