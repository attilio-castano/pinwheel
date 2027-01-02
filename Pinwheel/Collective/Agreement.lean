import Std

/-! Agreement by counting common offers. Each slot is a Boolean at each
sender. A positive decision requires k simultaneous offers in distinct
slots. This file reasons about the resulting relation, independently of
the time needed to observe the slots. -/
namespace Pinwheel.Collective.Slots

abbrev Mask := List Bool

def meet (x y : Mask) : Mask := List.zipWith (· && ·) x y

def weight (x : Mask) : Nat := x.count true

def common (x : Mask) (rest : List Mask) : Mask := rest.foldl meet x

/-- All masks in the same order as the Python unranker. -/
def subsets : Nat → Nat → List Mask
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (subsets n 0).map (false :: ·)
  | n + 1, k + 1 => (subsets n k).map (true :: ·) ++ (subsets n (k + 1)).map (false :: ·)

/-- Keep only the first k hits of each accepting diagonal entry. -/
def select : Nat → Mask → Mask
  | _, [] => []
  | n, false :: xs => false :: select n xs
  | 0, true :: xs => false :: select 0 xs
  | n + 1, true :: xs => true :: select n xs

abbrev Row := Mask × Mask

def witness (k : Nat) (row : Row) : Mask := select k (meet row.1 row.2)

structure Diagonal (n k : Nat) (rows : List Row) : Prop where
  width : ∀ r ∈ rows, r.1.length = n ∧ r.2.length = n
  accept : ∀ r ∈ rows, k ≤ weight (meet r.1 r.2)
  reject : rows.Pairwise (fun r s => weight (meet r.1 s.2) < k)

variable {n k : Nat} {rows : List Row}

private theorem good {x y : Mask} (same : x.length = y.length)
    (h : k ≤ weight (meet x y)) :
    let w := select k (meet x y)
    w.length = x.length ∧ weight w = k ∧ meet x w = w ∧ meet w y = w := by
  induction x generalizing y k
  all_goals cases y
  all_goals simp [meet, weight, select] at *
  · exact h.symm
  rename_i a xs ih b ys
  cases a
  all_goals cases b
  all_goals cases k
  all_goals simp [select] at h ⊢
  all_goals exact ih same (by omega)

private theorem shared {x w y : Mask} (l : meet x w = w) (r : meet w y = w) :
    weight w ≤ weight (meet x y) := by
  induction w generalizing x y
  · simp [weight]
  rename_i b ws ih
  cases x
  all_goals cases y
  all_goals simp [meet, weight, List.count_cons] at *
  refine Nat.add_le_add (ih l.2 r.2) ?_
  split
  · rename_i h
    simp [l.1 h, r.1 h]
  · exact Nat.zero_le _

private theorem listed {x : Mask} : x ∈ subsets x.length (weight x) := by
  induction x
  · simp [subsets, weight]
  rename_i bit xs ih
  cases bit
  all_goals simp [weight] at *
  · generalize xs.count true = k at *
    cases k
    all_goals simp [subsets, ih]
  · simp [subsets, ih]

/-- This bound even allows two different encoders. One triangle of
off-diagonal rejections is enough. -/
theorem capacity (h : Diagonal n k rows) :
    rows.length ≤ (subsets n k).length := by
  have g := fun row hr => good (((h.width row hr).1).trans (h.width row hr).2.symm) (h.accept row hr)
  have nd : (rows.map (witness k)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine h.reject.imp_of_mem (fun {r s} hr hs bad eq => ?_)
    have left : meet r.1 (witness k r) = witness k r := (g r hr).2.2.1
    rw [eq] at left
    exact Nat.not_le_of_lt bad (by simpa only [(g s hs).2.1, witness] using shared left (g s hs).2.2.2)
  rw [← List.length_map (f := witness k)]
  apply nd.length_le_of_subset
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
  simpa only [(g r hr).1, (h.width r hr).1, (g r hr).2.1, witness] using
    (listed (x := witness k r))

private theorem too_few (n k : Nat) (limit : n ≤ 11) (fit : k ≤ n)
    (small : n < 11 ∨ k < 4) : (subsets n k).length < 256 := by
  have h : ∀ a b : Fin 12, a.val < 11 ∨ b.val < 4 →
      (subsets a.val b.val).length < 256 := by decide +kernel
  exact h ⟨n, by omega⟩ ⟨k, by omega⟩ small

theorem byte_lower_bound (h : Diagonal n k rows) (size : 256 ≤ rows.length) :
    11 ≤ n ∧ (n = 11 → 4 ≤ k) := by
  obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 256) size)
  have fit := Nat.le_trans (h.accept r hr) (List.count_le_length (a := true))
  simp [meet, (h.width r hr).1, (h.width r hr).2] at fit
  have no := Nat.not_lt_of_le (Nat.le_trans size (capacity h))
  by_cases limit : n ≤ 11
  · have bound : ¬(n < 11 ∨ k < 4) := fun b => no (too_few n k limit fit b)
    omega
  · omega

theorem weight_le (x y : Mask) : weight (meet x y) ≤ weight x := by
  induction x generalizing y
  all_goals cases y
  all_goals simp [weight, meet, List.count_cons] at *
  rename_i a xs ih b ys
  refine Nat.add_le_add (ih ys) ?_
  split
  · rename_i h
    simp [h.1]
  · exact Nat.zero_le _

theorem strict {x y : Mask} (same : x.length = y.length)
    (h : weight x ≤ weight (meet x y)) : meet x y = x := by
  induction x generalizing y
  all_goals cases y
  all_goals simp [meet, weight, List.count_cons] at *
  rename_i a xs ih b ys
  have bound := weight_le xs ys
  simp only [weight, meet] at bound
  cases a
  all_goals cases b
  all_goals simp at h ⊢
  all_goals first | exact ih same h | omega

theorem meet_comm (x y : Mask) : meet x y = meet y x := by
  induction x generalizing y
  all_goals cases y
  all_goals simp_all [meet, Bool.and_comm]

@[simp] theorem meet_self (x : Mask) : meet x x = x := by
  simp [meet, List.zipWith_self]

theorem weight_common_le (x : Mask) (rest : List Mask) :
    weight (common x rest) ≤ weight x := by
  induction rest generalizing x
  · exact Nat.le_refl _
  rename_i y ys ih
  exact Nat.le_trans (ih (meet x y)) (weight_le x y)

/-- Equal-weight labels check unanimous agreement at arbitrary arity. -/
theorem agreement {x : Mask} {rest : List Mask}
    (shape : ∀ y ∈ rest, x.length = y.length ∧ weight y = weight x) :
    weight x ≤ weight (common x rest) ↔ ∀ y ∈ rest, y = x := by
  induction rest
  · simp [common]
  rename_i y ys ih
  obtain ⟨len, wt⟩ := shape y (by simp)
  specialize ih (fun z hz => shape z (List.mem_cons_of_mem _ hz))
  by_cases h : y = x
  · simpa [h, common] using ih
  simp only [List.forall_mem_cons, h, false_and, iff_false]
  intro enough
  have bound := Nat.le_trans enough (weight_common_le (meet x y) ys)
  have left := strict len bound
  rw [meet_comm, ← wt] at bound
  exact h ((strict len.symm bound).symm.trans ((meet_comm y x).trans left))

private theorem prefix_nd {xs : List Mask} (bit : Bool) (nd : xs.Nodup) :
    (xs.map (bit :: ·)).Nodup := by
  simpa [List.Nodup, List.pairwise_map] using nd

theorem labels_nodup (n k : Nat) : (subsets n k).Nodup := by
  induction n generalizing k
  all_goals cases k
  all_goals simp [subsets, List.nodup_append]
  · rename_i n ih
    exact prefix_nd _ (ih 0)
  · rename_i n ih k
    exact ⟨prefix_nd _ (ih k), prefix_nd _ (ih (k + 1))⟩

theorem labels_shape (n k : Nat) :
    ∀ x ∈ subsets n k, x.length = n ∧ weight x = k := by
  induction n generalizing k
  all_goals cases k
  all_goals simp only [subsets, List.forall_mem_append]
  all_goals simp [weight] at *
  · rename_i n ih
    exact ih 0
  · rename_i n ih k
    exact ⟨ih k, ih (k + 1)⟩

def byteLabels : List Mask := (subsets 11 4).take 256

theorem byte_labels :
    byteLabels.length = 256 ∧ byteLabels.Nodup ∧
    ∀ x ∈ byteLabels, x.length = 11 ∧ weight x = 4 := by
  refine ⟨by decide +kernel, ?_, fun x hx => labels_shape 11 4 x (List.mem_of_mem_take hx)⟩
  exact List.Sublist.nodup (List.take_sublist _ _) (labels_nodup _ _)

theorem byte_agreement {x : Mask} {rest : List Mask} (hx : x ∈ byteLabels)
    (hs : rest ⊆ byteLabels) :
    4 ≤ weight (common x rest) ↔ ∀ y ∈ rest, y = x := by
  have h := byte_labels.2.2 x hx
  rw [← h.2]
  apply agreement
  intro y hy
  obtain ⟨len, wt⟩ := byte_labels.2.2 y (hs hy)
  exact ⟨h.1.trans len.symm, wt.trans h.2.symm⟩

end Pinwheel.Collective.Slots
