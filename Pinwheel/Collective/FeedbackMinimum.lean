import Pinwheel.Collective.FeedbackSearch

/-! Meet in the middle on a proposed 23-symbol inverse rotation.
A prefix must preserve distinct images. A suffix must still be able
to reach all five targets. These tests discard entire subtrees. -/
namespace Pinwheel.Collective.Feedback.Index

def source : List Nat := [0, 1, 2, 3, 4]
def goal : List Nat := [4, 0, 1, 2, 3]

def arrive (w : List Bool) (x : Nat) := w.foldl hop x

def action (w : List Bool) (xs : List Nat) := xs.map (arrive w)

def fronts : Nat → List (List Nat)
  | 0 => [source]
  | n+1 =>
    ((fronts n).flatMap fun s => [action [false] s, action [true] s]).filter
      (fun s => decide s.Nodup)

def onto (w : List Bool) :=
  let image := action w (List.range 36)
  goal.all image.contains

def backs : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((backs n).flatMap fun w => [false :: w, true :: w]).filter onto

def separated :=
  (fronts 12).all fun s => (backs 11).all fun w => action w s != goal

variable {q n : Nat} {u v : List Bool} {s : List Nat}

theorem arrive_append (u v : List Bool) (q : Nat) :
    arrive (u ++ v) q = arrive v (arrive u q) := List.foldl_append

theorem action_append (u v : List Bool) (s : List Nat) :
    action (u ++ v) s = action v (action u s) := by
  simp [action, List.map_map, Function.comp_def, arrive_append]

private theorem distinct (live : (action u s).Nodup) : s.Nodup := by
  exact List.Pairwise.of_map (arrive u) (fun _ _ diff eq => diff (congrArg _ eq)) live

private theorem forward (layer : s ∈ fronts n) (live : (action u s).Nodup) :
    action u s ∈ fronts (n+u.length) := by
  induction u generalizing s n
  · simpa [action, show arrive [] = id by rfl] using layer
  rename_i b u ih
  rw [show b :: u = [b] ++ u by rfl, action_append] at live ⊢
  rw [List.length_append, List.length_singleton, show n + (1+u.length) = n+1+u.length by omega]
  apply ih _ live
  rw [fronts]
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨s, layer, ?_⟩, decide_eq_true (distinct live)⟩
  cases b <;> simp

theorem advance (u : List Bool) (small : q < 36) :
    arrive u q < 36 ∧ entry (arrive u q) = run (entry q) u := by
  induction u generalizing q
  · exact ⟨small, rfl⟩
  rename_i b u ih
  obtain ⟨bound, eq⟩ := transition ⟨_,small⟩ b
  obtain ⟨limit, ends⟩ := ih (q := hop q b) bound
  refine ⟨limit, ?_⟩
  change entry (arrive u (hop q b)) = run (slot (entry q) b) u
  rw [ends, eq]

private theorem indices (w : List Bool) (small : ∀ q ∈ s, q < 36) :
    ∀ x ∈ action w s, x < 36 := by
  intro x mem
  obtain ⟨q, member, rfl⟩ := List.mem_map.mp mem
  exact (advance w (small _ member)).1

private theorem covers (small : ∀ q ∈ s, q < 36) (eq : action v s = goal) :
    onto v := by
  apply List.all_eq_true.mpr
  intro q atGoal
  rw [← eq] at atGoal
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp atGoal
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨i, List.mem_range.mpr (small _ hi), rfl⟩)

private theorem backward (small : ∀ q ∈ s, q < 36) (eq : action v s = goal) :
    v ∈ backs v.length := by
  induction v generalizing s
  · simp [backs]
  rename_i b v ih
  rw [List.length_cons, backs]
  refine List.mem_filter.mpr ⟨?_, covers small eq⟩
  rw [show b :: v = [b] ++ v by rfl, action_append] at eq
  refine List.mem_flatMap.mpr ⟨v, ih (indices [b] small) eq, ?_⟩
  cases b <;> simp

theorem impossible (check : separated) (hu : u.length = 12) (hv : v.length = 11)
    (eq : action (u ++ v) source = goal) : False := by
  rw [action_append] at eq
  have left := forward (n := 0) (s := source) (u := u) (by simp [fronts])
    (distinct (u := v) (by rw [eq]; decide))
  have right := backward (indices u (s := source) (by decide)) eq
  rw [hu] at left
  rw [hv] at right
  have no := List.all_eq_true.mp (List.all_eq_true.mp check _ left) _ right
  simp [eq] at no

def previous (q : Digit) : Digit := q + 4

theorem longer (all : Complete n) : Complete (n+1) := by
  intro f
  obtain ⟨w, len, ok⟩ := all (fun i => previous (f i))
  refine ⟨w ++ [true], by simp [len], fun i => ?_⟩
  rw [append, ok]
  change slot (phase (previous (f i))) true = phase (f i)
  rw [rotation, show rotate (previous (f i)) = f i from
    (show ∀ q, rotate (previous q) = q by decide) (f i)]

theorem extend (all : Complete n) (k : Nat) : Complete (n+k) := by
  induction k
  · exact all
  rename_i k ih
  exact longer ih

theorem minimum (check : separated) (all : Complete n) : 24 ≤ n := by
  apply Nat.le_of_not_gt
  intro short
  have full := extend all (23-n)
  rw [Nat.add_sub_of_le (by omega)] at full
  obtain ⟨w, len, prev⟩ := full previous
  have good (q : Digit) : arrive w q.val = (previous q).val := by
    obtain ⟨bound, eq⟩ := advance (q := q.val) w (by omega)
    rw [represented, prev] at eq
    exact unique ⟨_, bound⟩ (previous q) eq
  apply impossible check (u := w.take 12) (v := w.drop 12) (by simp [len]) (by simp [len])
  rw [List.take_append_drop]
  change [arrive w (0 : Digit).val, arrive w (1 : Digit).val, arrive w (2 : Digit).val,
    arrive w (3 : Digit).val, arrive w (4 : Digit).val] = goal
  rw [good, good, good, good, good]
  rfl

end Pinwheel.Collective.Feedback.Index
