import Pinwheel.Collective.ProductSwap

/-! Completeness of ordered enumeration. The first feasible
extension of a partial family cannot be improved by a symmetry of
that family. We can use this fact without computing its orbits. -/
namespace Pinwheel.Collective.Triangle.Search

variable {op : Product} {p q : Side} {f g : Family} {a b : M} {x y : Nat} {n : Nat} {xs : Family}

theorem trialFirst {choose : Nat → Family → Bool} {valid : Nat → Prop}
    (some : ∃ x, valid x) (inside : ∀ x, valid x → x ∈ xs)
    (step : ∀ z zs, valid z → (∀ x, valid x → x ∈ z::zs) → choose z zs) :
    trial choose xs := by
  induction xs with
  | nil =>
    obtain ⟨z, hz⟩ := some
    exact False.elim (List.not_mem_nil (inside z hz))
  | cons x xs ih =>
    rw [trial, Bool.or_eq_true]
    by_cases v : valid x
    · exact Or.inl (step x xs v inside)
    right
    apply ih
    intro z hz
    exact (List.mem_cons.mp (inside z hz)).resolve_left fun eq => v (eq ▸ hz)

theorem complete (nd : f.Nodup) (sub : f ⊆ labels p) (inj : Injects p)
    (sum : 0 + f.length = 6) : f.Perm (labels p) := by
  rw [List.perm_ext_iff_of_nodup nd (unique inj)]
  intro z
  refine ⟨fun mem => sub mem, fun mem => ?_⟩
  apply Classical.byContradiction
  intro no
  have larger := List.nodup_cons.mpr ⟨no, nd⟩
  have le := larger.length_le_of_subset (List.cons_subset.mpr ⟨mem, sub⟩)
  rw [List.length_cons, sixLabels] at le
  omega

theorem unused (inj : Injects p) (sum : n + 1 + f.length = 6) :
    ∃ z, z ∉ f ∧ z ∈ labels p := by
  apply Classical.byContradiction
  intro no
  have sub : labels p ⊆ f := fun z mem => Classical.byContradiction fun ne =>
    no ⟨z, ne, mem⟩
  have le := (unique inj).length_le_of_subset sub
  rw [sixLabels] at le
  omega

theorem leftOver (inj : Injects p) (sum : n + 1 + f.length = 6)
    (ok : ∀ z, z ∉ f → z ∈ labels p → z ∈ x::xs) : n ≤ xs.length := by
  have sub : labels p ⊆ f ++ (x::xs) := by
    intro z hz
    by_cases mem : z ∈ f
    · exact List.mem_append_left _ mem
    exact List.mem_append_right _ (ok z mem hz)
  have le := (unique inj).length_le_of_subset sub
  rw [sixLabels, List.length_append, List.length_cons] at le
  omega

theorem keepColumn (h : Separates mul p q) (l : f.Perm (labels p))
    (nd : g.Nodup) (sub : g ⊆ labels q) (sum : n + g.length = 6)
    (cover : ∀ z, z ∉ g → z ∈ labels q → z ∈ xs) : column f n g xs := by
  have inj := forward.injective h
  induction n generalizing g xs with
  | zero => exact viable h l (complete nd sub inj sum)
  | succ n ih =>
    rw [column]
    apply trialFirst (unused inj sum) (fun z hz => cover z hz.1 hz.2)
    rintro z zs ⟨fresh, mem⟩ first
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨leftOver inj sum (fun x hx mx => first x ⟨hx,mx⟩), ?_⟩
    apply ih (List.nodup_cons.mpr ⟨fresh, nd⟩) (List.cons_subset.mpr ⟨mem, sub⟩)
    · rw [List.length_cons]
      omega
    intro y new my
    simp only [List.mem_cons, not_or] at new
    have later := (List.mem_cons.mp (first y ⟨new.2, my⟩)).resolve_left new.1
    exact List.mem_filter.mpr ⟨later, forward.different h l.subset (Ne.symm new.1) mem my⟩

theorem columns (h : Separates mul p q) (l : f.Perm (labels p)) :
    column f 6 [] (cols.filter (distinct f)) := by
  apply keepColumn h l (by simp) (by simp) (by simp)
  intro z _ hz
  refine List.mem_filter.mpr ⟨backward.sub h.swap hz, ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  exact backward.chosen h.swap ha l

theorem renamed (h : Separates mul p q) (i : Fin 5) :
    Separates mul (exchange i ∘ p) (exchange i ∘ q) := by
  intro a b c d eq
  simp only [Function.comp_apply, andExchange] at eq
  apply h
  simpa only [involution] using congrArg (exchange i) eq

theorem flipped (hx : x ∈ labels p) (i : Fin 5) :
    flip i.val x ∈ labels (exchange i ∘ p) ∧ flip i.val (flip i.val x) = x := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  rw [← exchangeNat, ← exchangeNat, involution]
  exact ⟨List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩

def possible (f : Family) : Prop :=
  ∃ p q, Separates mul p q ∧ f ⊆ labels p

def validNext (f : Family) (x : Nat) := x ∉ f ∧ possible (x::f)

theorem orbit (good : validNext f x)
    (least : ∀ z, validNext f z → z ∈ x::xs) : canonical f x xs := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj' : j < 5 := by simp at hj; omega
  let i : Fin 5 := ⟨j,hj'⟩
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, Bool.not_eq_true']
  by_cases same : f.all fun z => f.contains (flip j z)
  · left
    have fix : ∀ y ∈ f, flip i.val y ∈ f := by
      simpa only [List.all_eq_true, List.contains_iff_mem] using same
    obtain ⟨fresh, p, q, h, sub⟩ := good
    obtain ⟨hx, small⟩ := List.cons_subset.mp sub
    obtain ⟨hit, twice⟩ := flipped hx i
    apply List.mem_cons.mp
    apply least
    refine ⟨fun e => fresh (twice ▸ fix _ e), _, _, renamed h i, List.cons_subset.mpr ⟨hit, ?_⟩⟩
    intro y hy
    have swapped := (flipped (small (fix y hy)) i).1
    rw [(flipped (small hy) i).2] at swapped
    exact swapped
  · exact Or.inr (Bool.eq_false_iff.mpr same)

theorem rows (ok : possible f) (nd : f.Nodup) (sum : n + f.length = 6)
    (cover : ∀ z, validNext f z → z ∈ xs) : row n f xs := by
  induction n generalizing f xs with
  | zero =>
    obtain ⟨p, q, h, sub⟩ := ok
    exact columns h (complete nd sub (backward.injective h.swap) sum)
  | succ n ih =>
    rw [row]
    obtain ⟨p, q, h, sub⟩ := ok
    obtain ⟨z, fresh, mem⟩ := unused (backward.injective h.swap) sum
    have existsNext : ∃ z, validNext f z :=
      ⟨z, fresh, p, q, h, List.cons_subset.mpr ⟨mem, sub⟩⟩
    apply trialFirst existsNext cover
    intro x tail good first
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, orbit good first⟩, ?_⟩
    · apply leftOver (backward.injective h.swap) sum
      exact fun y ny my => first y ⟨ny, p, q, h, List.cons_subset.mpr ⟨my, sub⟩⟩
    · apply ih good.2 (List.nodup_cons.mpr ⟨good.1, nd⟩)
      · rw [List.length_cons]
        omega
      rintro y ⟨new, r, s, works, inside⟩
      simp only [List.mem_cons, not_or] at new
      obtain ⟨hy, rest⟩ := List.cons_subset.mp inside
      apply (List.mem_cons.mp (first y ⟨new.2, r, s, works, ?_⟩)).resolve_left new.1
      exact List.cons_subset.mpr ⟨hy, (List.cons_subset.mp rest).2⟩

theorem accepted (h : Separates mul p q) : row 6 [] cols := by
  apply rows ⟨p, q, h, by simp⟩ (by simp) (by simp)
  rintro z ⟨_, u, v, ok, sub⟩
  exact forward.sub ok (List.cons_subset.mp sub).1

end Pinwheel.Collective.Triangle.Search
