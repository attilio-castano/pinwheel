import Std

/-! One unsaturated guard, viewed at the raw tick.
The phase is the number of ticks until eligible. An active tick is
a cyclic predecessor, a quiet tick is a saturating predecessor.
An event budget and stop behavior are separate from this model. -/
namespace Pinwheel.Collective.Cycle

def tick (p q : Nat) (active : Bool) := if q == 0 && active then p-1 else q-1

def act (p : Nat) (w : List Bool) (q : Nat) := w.foldl (tick p) q

variable {p q n i j : Nat}

@[simp] theorem nil (p q : Nat) : act p [] q = q := rfl

theorem cons (p q : Nat) (b : Bool) (w : List Bool) :
    act p (b :: w) q = act p w (tick p q b) := rfl

theorem append (p q : Nat) (w v : List Bool) :
    act p (w ++ v) q = act p v (act p w q) := List.foldl_append

def on (n : Nat) := List.replicate n true
def off (n : Nat) := List.replicate n false

theorem closed (w : List Bool) (h : q < p) : act p w q < p := by
  induction w generalizing q
  · exact h
  rename_i b w ih
  apply ih
  unfold tick
  split <;> omega

@[simp] theorem wait (p q n : Nat) : act p (off n) q = q-n := by
  induction n generalizing q
  · rfl
  rename_i n ih
  rw [off, List.replicate_succ, cons]
  simp only [tick, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  change act p (off n) (q-1) = _
  rw [ih]
  omega

theorem short (p : Nat) (h : n ≤ q) : act p (on n) q = q-n := by
  induction n generalizing q
  · rfl
  rename_i n ih
  rw [on, List.replicate_succ, cons]
  have sub : tick p q true = q-1 := by simp [tick, show q ≠ 0 by omega]
  rw [sub]
  change act p (on n) (q-1) = _
  rw [ih (by omega)]
  omega

theorem cross (h : q < n) (atMost : n ≤ p) : act p (on n) q = p+q-n := by
  have split : on n = on q ++ (true :: on (n-q-1)) := by
    rw [on, on, on, ← List.replicate_succ, List.replicate_append_replicate]
    congr 1
    omega
  rw [split, append, short p (Nat.le_refl q), Nat.sub_self, cons]
  change act p (on (n-q-1)) (p-1) = _
  rw [short p (by omega)]
  omega

@[simp] theorem turn (h : q < p) : act p (on p) q = q := by
  rw [cross h (Nat.le_refl _)]
  omega

/-- Withhold precisely the hits in [i,j). Phases in the interval
coalesce at j. If j=p, use phase zero of the next cycle. -/
def merge (p i j : Nat) := on i ++ off (j-i) ++ on (p-j)

theorem merge_length (a : i ≤ j) (b : j ≤ p) : (merge p i j).length = p := by
  simp [merge, on, off]
  omega

theorem merged (a : i ≤ j) (b : j ≤ p) (r : q < p) :
    act p (merge p i j) q = if q < i then q else (max q j) % p := by
  rw [merge, append, append, wait]
  by_cases before : q < i
  · rw [if_pos before, cross before (by omega), short p (by omega)]
    omega
  rw [if_neg before, short p (show i ≤ q by omega)]
  by_cases small : q < j
  · rw [Nat.max_eq_right (by omega), show q-i-(j-i) = 0 by omega]
    by_cases final : j = p
    · subst j; simp [on]
    rw [cross (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.max_eq_left (by omega), Nat.mod_eq_of_lt r, cross (by omega) (by omega)]
  omega

/-- The cut is fixed, and all points move weakly forward in
the unrolled interval [0,p]. -/
structure Forward (p : Nat) (g : Nat → Nat) : Prop where
  root : g 0 = 0
  moves : ∀ i, i ≤ p → i ≤ g i
  limit : ∀ i, i ≤ p → g i ≤ p
  order : ∀ i j, i ≤ j → j ≤ p → g i ≤ g j

def sweep (p : Nat) (g : Nat → Nat) : Nat → List Bool
  | 0 => []
  | i+1 => merge p (i+1) (g (i+1)) ++ sweep p g i

variable {g : Nat → Nat} (f : Forward p g)
include f

theorem duration (bound : n ≤ p) : (sweep p g n).length = n*p := by
  induction n
  · simp [sweep]
  rename_i k ih
  rw [sweep, List.length_append, merge_length (f.moves _ bound) (f.limit _ bound), ih (by omega), Nat.succ_mul, Nat.add_comm]

private theorem stable (bound : n ≤ p) (r : q < p) (far : q = 0 ∨ g n ≤ q) :
    act p (sweep p g n) q = q := by
  induction n
  · rfl
  rename_i k ih
  have m := f.moves _ bound
  have o := f.order k (k+1) (by omega) bound
  rw [sweep, append, merged m (f.limit _ bound) r]
  have rule : (if q < k+1 then q else max q (g (k+1)) % p) = q := by
    split
    · rfl
    rw [Nat.max_eq_left (by omega), Nat.mod_eq_of_lt r]
  rw [rule]
  exact ih (by omega) (by omega)

theorem swept (bound : n ≤ p) (r : q < p) (le : q ≤ n) :
    act p (sweep p g n) q = g q % p := by
  induction n
  · obtain rfl : q = 0 := by omega
    simp [sweep, f.root]
  rename_i k ih
  have m := f.moves _ bound
  have hi := f.limit _ bound
  rw [sweep, append, merged m hi r]
  by_cases prior : q < k+1
  · rw [if_pos prior]
    exact ih (by omega) (by omega)
  obtain rfl : q = k+1 := by omega
  rw [if_neg prior, Nat.max_eq_right m]
  apply stable f (by omega) (Nat.mod_lt _ (by omega))
  by_cases eq : g (k+1) = p
  · simp [eq]
  right
  rw [Nat.mod_eq_of_lt (by omega)]
  exact f.order _ _ (by omega) bound

end Pinwheel.Collective.Cycle
