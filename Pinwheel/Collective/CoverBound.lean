import Pinwheel.Collective.Conversation

/-! A coverage query has two private inputs on one side and an arbitrary
Boolean matrix on the other side. All n suppliers can cooperate freely
on their side of the cut. -/
namespace Pinwheel.Collective.Coverage

open Conversation

variable {n m : Nat}

abbrev Query (n m : Nat) := BitVec n × BitVec m
abbrev Matrix (n m : Nat) := Fin n → Fin m → Bool

def Covered (q : Query n m) (a : Matrix n m) :=
  ∀ j : Fin m, q.2[j.val] → ∃ i : Fin n, q.1[i.val] ∧ a i j

def Within (x y : BitVec n) := ∀ i : Fin n, x[i.val] → y[i.val]

def rectangle (s : BitVec n) (t : BitVec m) : Matrix n m :=
  fun i j => !s[i.val] && t[j.val]

theorem Within.le {x y : BitVec n} (h : Within x y) : x.toNat ≤ y.toNat := by
  have andEq : x &&& y = x := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have := h ⟨i, hi⟩
    simp [BitVec.getElem_and]
    simpa using this
  rw [← andEq, BitVec.toNat_and]
  exact Nat.and_le_right

theorem absent {x : BitVec n} (pos : 0 < x.toNat) : ¬Within x 0 := by
  intro h
  have := h.le
  simp at this
  omega

theorem cover_rect (q : Query n m) (s : BitVec n) (t : BitVec m)
    (hi : 0 < q.2.toNat) :
    Covered q (rectangle s t) ↔ ¬Within q.1 s ∧ Within q.2 t := by
  simp only [Covered, rectangle, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro h
    constructor
    · intro subset
      apply absent hi
      intro j bit
      obtain ⟨i, ok, outside, _⟩ := h j bit
      have := subset i ok
      rw [outside] at this
      contradiction
    intro j bit
    obtain ⟨_, _, _, yes⟩ := h j bit
    exact yes
  rintro ⟨outside, subset⟩ j yes
  unfold Within at outside
  simp only [Classical.not_forall, Bool.not_eq_true] at outside
  obtain ⟨i, bit, neg⟩ := outside
  exact ⟨i, bit, neg, subset j yes⟩

abbrev Exchange (n m : Nat) := Tree (Query n m) (Matrix n m)

def Correct (t : Exchange n m) :=
  ∀ a q, t.read a q = true ↔ Covered q a

/-- Removing the all-selected column leaves a containment test
on each of the two inputs. -/
def difference (t : Exchange n m) (z : Query n m) :=
  add (t.read (rectangle 0 z.2)) (t.read (rectangle z.1 z.2))

theorem contains {t : Exchange n m} (good : Correct t)
    (q z : Query n m) (hx : 0 < q.1.toNat) (hy : 0 < q.2.toNat) :
    difference t z q = true ↔ Within q.1 z.1 ∧ Within q.2 z.2 := by
  have one := (good _ q).trans (cover_rect q 0 z.2 hy)
  have two := (good _ q).trans (cover_rect q z.1 z.2 hy)
  have := absent hx
  unfold difference add
  grind

def count (n : Nat) := 2^n - 1

def request (n m : Nat) (i : Fin (count n * count m)) : Query n m :=
  (BitVec.ofNat n (i.val / count m + 1), BitVec.ofNat m (i.val % count m + 1))

private theorem digits (i : Fin (count n * count m)) :
    (request n m i).1.toNat = i.val / count m + 1 ∧
    (request n m i).2.toNat = i.val % count m + 1 := by
  have hm : 0 < count m := Nat.pos_of_ne_zero fun e => by have := i.isLt; simp [e] at this
  have q := (Nat.div_lt_iff_lt_mul hm).mpr i.isLt
  have r := Nat.mod_lt i.val hm
  simp only [request, BitVec.toNat_ofNat]
  constructor <;> apply Nat.mod_eq_of_lt
  · exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt q) (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
  exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt r) (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))

private theorem order {i j : Fin (count n * count m)}
    (x : Within (request n m i).1 (request n m j).1)
    (y : Within (request n m i).2 (request n m j).2) : i.val ≤ j.val := by
  have q := x.le
  have r := y.le
  rw [(digits i).1, (digits j).1] at q
  rw [(digits i).2, (digits j).2] at r
  have both := Nat.add_le_add (Nat.mul_le_mul_left (count m)
    (Nat.le_of_succ_le_succ q)) (Nat.le_of_succ_le_succ r)
  simpa only [Nat.div_add_mod] using both

theorem full {fs : List (Query n m → Bool)} (test : Query n m → Query n m → Bool)
    (columns : ∀ z, Span fs (test z))
    (law : ∀ q z : Query n m, 0 < q.1.toNat → 0 < q.2.toNat →
      (test z q = true ↔ Within q.1 z.1 ∧ Within q.2 z.2)) :
    count n * count m ≤ fs.length := by
  have this : ∀ i j, test (request n m j) (request n m i) = true ↔
      Within (request n m i).1 (request n m j).1 ∧ Within (request n m i).2 (request n m j).2 := by
    intro i j
    apply law
    · rw [(digits i).1]
      exact Nat.succ_pos _
    rw [(digits i).2]
    exact Nat.succ_pos _
  refine Span.triangular (request n m) (fun j => test (request n m j)) (fun _ => columns _) ?_ ?_
  · exact fun i => (this i i).mpr ⟨fun _ v => v, fun _ v => v⟩
  intro i j h
  exact (this i j).mp h |>.elim order

theorem large (hn : 2 ≤ n) (hm : 2 ≤ m) :
    2^(n+m) < 2 * (count n * count m) := by
  have hn' : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hm' : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have left := Nat.mul_le_mul_right (2^m) hn'
  have right := Nat.mul_le_mul_left (2^n) hm'
  rw [Nat.pow_add, count, count, Nat.sub_mul, Nat.one_mul, Nat.mul_sub (2^n), Nat.mul_one]
  omega

theorem depth {t : Exchange n m} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (rank : count n * count m ≤ t.basis.length) : n+m ≤ t.depth := by
  have less : 2^(n+m) < 2^(t.depth+1) := by
    rw [Nat.pow_succ]
    have := large hn hm
    have size := t.size
    omega
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp less)

theorem rank {t : Exchange n m} (good : Correct t) :
    count n * count m ≤ t.basis.length :=
  full (difference t) (fun _ => .sum (t.columns _) (t.columns _)) (contains good)

/-- Even adaptive, variable-length ordinary binary conversations
need n+m bits in the worst case, for one requester answer bit. -/
theorem necessary {t : Exchange n m} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (good : Correct t) : n+m ≤ t.depth :=
  depth hn hm (rank good)

end Pinwheel.Collective.Coverage
