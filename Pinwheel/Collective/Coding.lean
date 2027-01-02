import Std

/-! Equality from elapsed time. In one round everyone holds a shared line
low, releases it and waits for the last release. Work in the ideal
synchronous model with the 14-clock base round and 8-clock digit spacing
used by the timed pin programs. Only the final time reaches the decoder.
A new round starts from a common cut. This file does not assume a decoding
threshold, a constant sum, or equal lengths *between* different codebooks. -/
namespace Pinwheel.Collective

abbrev Word := List Nat

def joinCost (x y : Word) : Nat := (List.zipWith max x y).sum

def rise (x y : Word) : Nat := 14 * x.length + 8 * joinCost x y

/-- Users of this model must also establish equal program lengths. -/
def Separates (codes : List Word) (accept : Nat → Bool) : Prop :=
  (∀ x ∈ codes, accept (rise x x) = true) ∧
  codes.Pairwise (fun x y => accept (rise x y) = false)

/-- All vectors of length r whose sum is at most k. -/
def tails : Nat → Nat → List Word
  | 0, _ => [[]]
  | r + 1, k => (List.range (k + 1)).flatMap fun a =>
      (tails r (k - a)).map (a :: ·)

variable {codes : List Word} {accept : Nat → Bool} {r : Nat}

private theorem small (r : Nat) (h : r ≤ 8) :
    (tails r.pred ((125 - 14 * r) / 8)).length < 256 := by
  have bound : ∀ n : Fin 9, (tails n.val.pred ((125 - 14 * n.val) / 8)).length < 256 := by decide +kernel
  exact bound ⟨r, Nat.lt_succ_of_le h⟩

private theorem tail_collision (a b : Word) (len : a.length = b.length) (h : a.tail = b.tail) :
    rise a b = rise a a ∨ rise a b = rise b b := by
  match a, b with
  | [], [] => exact Or.inl rfl
  | x :: xs, y :: ys =>
    simp only [List.tail_cons] at h
    simp [rise, joinCost, h]
    omega

private theorem distinct_tails (uniform : ∀ x ∈ codes, x.length = r)
    (sep : Separates codes accept) :
    (codes.map List.tail).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine sep.2.imp_of_mem (fun {x y} hx hy no h => ?_)
  rcases tail_collision x y ((uniform x hx).trans (uniform y hy).symm) h with ex | ey
  · simp [ex, sep.1 x hx] at no
  · simp [ey, sep.1 y hy] at no

theorem mem_tails {k : Nat} (x : Word) (h : x.sum ≤ k) : x ∈ tails x.length k := by
  induction x generalizing k with
  | nil => simp [tails]
  | cons a xs ih =>
    simp [tails] at h ⊢
    exact ⟨by omega, ih (by omega)⟩

@[simp] theorem self_cost (x : Word) : joinCost x x = x.sum := by
  induction x
  all_goals simp_all [joinCost]

private theorem covers (uniform : ∀ x ∈ codes, x.length = r)
    (fast : ∀ x ∈ codes, rise x x < 126) :
    codes.map List.tail ⊆ tails r.pred ((125 - 14 * r) / 8) := by
  intro word h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  rw [← uniform x hx, Nat.pred_eq_sub_one, ← List.length_tail]
  apply mem_tails
  specialize fast x hx
  simp only [rise, self_cost] at fast
  cases x
  all_goals simp at fast ⊢
  omega

/-- With one common encoding and a decision from time alone, some agreement
among 256 possible values must take at least 126 ticks. Even a nonmonotone
decoder or a larger digit alphabet cannot improve this bound. -/
theorem byte_lower_bound (uniform : ∀ x ∈ codes, x.length = r)
    (sep : Separates codes accept) (size : 256 ≤ codes.length) :
    ∃ x ∈ codes, 126 ≤ rise x x := by
  apply Classical.byContradiction
  intro none
  have fast : ∀ x ∈ codes, rise x x < 126 :=
    fun x hx => Nat.lt_of_not_le (fun slow => none ⟨x, hx, slow⟩)
  have h := (distinct_tails uniform sep).length_le_of_subset (covers uniform fast)
  rw [List.length_map] at h
  apply Nat.not_le_of_lt (small r ?_) (Nat.le_trans size h)
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 256) size)
  have b : 14 * x.length + 8 * joinCost x x < 126 := fast x hx
  rw [uniform x hx] at b
  omega

/-- A distance in *digit* units. The required equal lengths keep zipWith
from discarding unmatched data. -/
def distance (a b : Word) : Nat :=
  (List.zipWith (fun x y => x - y + (y - x)) a b).sum

theorem double_cost (a b : Word) (same : a.length = b.length) :
    2 * joinCost a b = a.sum + b.sum + distance a b := by
  induction a generalizing b
  all_goals cases b
  all_goals simp [joinCost, distance] at *
  rename_i x xs ih y ys
  specialize ih ys same
  omega

theorem zero_distance (a b : Word) (same : a.length = b.length) :
    distance a b = 0 ↔ a = b := by
  induction a generalizing b
  all_goals cases b
  all_goals simp_all [distance]
  omega

/-- The five-round construction, in lexicographic order as in the assembler. -/
def byteBook : List Word :=
  ((tails 4 7).map fun xs => xs ++ [7 - xs.sum]).take 256

def byteShape (x : Word) : Prop := x.length = 5 ∧ x.sum = 7

instance (x : Word) : Decidable (byteShape x) := inferInstanceAs (Decidable (_ ∧ _))

theorem byte_time {a b : Word} (x : byteShape a) (y : byteShape b) :
    rise a b = 126 + 4 * distance a b := by
  have h := double_cost a b (x.1.trans y.1.symm)
  simp only [x.2, y.2, rise, x.1] at h ⊢
  omega

/-- Marker high at edge 136. Equality reads low. The raw input selected
by the unguarded receiver is six clocks after the last rise. -/
theorem byte_decision {a b : Word} (x : byteShape a) (y : byteShape b) :
    rise a b + 6 < 136 ↔ a = b := by
  rw [← zero_distance a b (x.1.trans y.1.symm), byte_time x y]
  omega

theorem separates_of_shape (nd : codes.Nodup) (shape : ∀ x ∈ codes, byteShape x) :
    Separates codes (fun t => decide (t + 6 < 136)) := by
  constructor
  · exact fun x hx => decide_eq_true ((byte_decision (shape x hx) (shape x hx)).mpr rfl)
  · exact List.Pairwise.imp_of_mem (fun {x y} hx hy ne =>
      decide_eq_false (fun good => ne ((byte_decision (shape x hx) (shape y hy)).mp good))) nd

set_option maxHeartbeats 800000 in
theorem byte_book :
    byteBook.length = 256 ∧ byteBook.Nodup ∧ ∀ x ∈ byteBook, byteShape x := by
  decide +kernel

theorem byte_upper_bound : Separates byteBook (fun t => decide (t + 6 < 136)) :=
  separates_of_shape byte_book.2.1 byte_book.2.2

end Pinwheel.Collective
