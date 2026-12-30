import Pinwheel.Collective.RankPanel
import Pinwheel.Collective.Agreement

/-! Feed the same panel ordinary bitmaps. A high lasts three or
seven clocks, with a low boundary. In the second case we get two
hits for the price of one TX bit and four additional clocks. -/
namespace Pinwheel.Collective.Rank

open Slots Pipeline

inductive Metric
  | overlap
  | hamming
  deriving DecidableEq

def distance (x y : Mask) := weight (x.zipWith (· ^^ ·) y)

variable {x y : Mask}

namespace Metric

def copies : Metric → Nat
  | .overlap => 1
  | .hamming => 2

def tests (m : Metric) (x y : Mask) :=
  (meet x y).flatMap fun bit => List.replicate m.copies bit

/-- The value in START is one more than this number. The key
weight is independent of the particular query. -/
def budget (m : Metric) (y : Mask) (penalty : Nat) :=
  y.length + penalty + if m = .hamming then weight y else 0

def cost (m : Metric) (x y : Mask) (penalty : Nat) :=
  match m with
  | .overlap => x.length - weight (meet x y) + penalty
  | .hamming => x.length - weight x + distance x y + penalty

theorem hamming_eq (same : x.length = y.length) :
    2 * weight (meet x y) + distance x y = weight x + weight y := by
  induction x generalizing y <;> cases y <;> simp [distance, weight, meet] at *
  rename_i a xs ih b ys
  have eq := ih same
  cases a <;> cases b <;> simp <;> omega

theorem expanded (m : Metric) (bits : Mask) :
    weight (bits.flatMap fun bit => List.replicate m.copies bit) = m.copies * weight bits ∧
    (bits.flatMap fun bit => List.replicate m.copies bit).length = m.copies * bits.length := by
  induction bits
  · simp [weight]
  rename_i z bits ih
  rw [List.flatMap_cons, List.length_append, ih.2, List.length_replicate]
  have counts := ih.1
  unfold weight at counts ⊢
  rw [List.count_append, counts, List.count_cons, List.length_cons, Nat.mul_succ]
  cases m <;> cases z <;> simp [copies, Nat.mul_succ, Nat.add_comm]

theorem charged (m : Metric) (same : x.length = y.length) (penalty : Nat) :
    m.budget y penalty = weight (m.tests x y) + m.cost x y penalty := by
  rw [tests, (expanded _ _).1]
  have keys : weight (meet x y) ≤ x.length := by
    exact Nat.le_trans List.count_le_length (by simp [meet, same])
  have question : weight x ≤ x.length := List.count_le_length
  have eq := hamming_eq same
  cases m <;> simp [cost, budget, copies] <;> omega

theorem size (m : Metric) (same : x.length = y.length) :
    (m.tests x y).length = m.copies * x.length := by
  rw [tests, (expanded _ _).2]
  simp [meet, same]

theorem cap (m : Metric) (same : x.length = y.length) (penalty : Nat) :
    m.cost x y penalty ≤ m.copies*x.length+penalty := by
  have q := charged m same penalty
  have w : weight y ≤ y.length := List.count_le_length
  cases m <;> simp [budget, copies] at q ⊢ <;> omega

end Metric

namespace Panel

variable {ι : Type} {a b t base : Nat} {bank : Panel ι a b}

/-- One four-clock opportunity. In a zero column one of the
sources denies the whole interval. In a one column only the
first tick matters. This covers both halves of a double hit. -/
structure Column (bank : Panel ι a b) (t : Nat) (row : ι → Bool) : Prop where
  allow : (∀ i, ((bank.engine i).state t).pins = {}) →
    ∀ i, row i → test (bank.engine i) t
  deny : ∀ i, row i = false → ∀ j < 4, test (bank.engine i) (t+j) = false

def Stream (bank : Panel ι a b) (t : Nat) : List (ι → Bool) → Prop
  | [] => True
  | row :: rest => bank.Column t row ∧ bank.Stream (t+4) rest

def Pending (bank : Panel ι a b) (t : Nat) (rows : List (ι → Bool)) :=
  ∀ i, Armed (bank.engine i) t (weight (rows.map (· i)) + bank.cost i)

theorem consume {r : ι → Bool} {rows : List (ι → Bool)}
    (ready : bank.Pending t (r :: rows)) (bit : bank.Column t r) :
    bank.Pending (t+4) rows := by
  intro i
  have w := ready i
  unfold weight at w ⊢
  rw [List.map_cons, List.count_cons] at w
  cases e : r i
  · simp [e] at w
    exact (pauses w (show 2 ≤ 4 by omega) (bit.deny i e)).1
  simp only [e, BEq.rfl, if_true, Nat.add_right_comm _ 1] at w
  exact (rearm w (bit.allow (fun k => (ready k).openX) i e)).1

theorem tally {rows : List (ι → Bool)}
    (ready : bank.Pending t rows) (input : bank.Stream t rows) :
    bank.Round 0 (t+4*rows.length) := by
  induction rows generalizing t
  · intro i
    simpa [weight] using (ready i)
  rename_i r rows ih
  obtain ⟨bit, rest⟩ := input
  rw [List.length_cons, Nat.mul_succ, show t+(4*rows.length+4) = t+4+4*rows.length by omega]
  exact ih (consume ready bit) rest

/-- All START budgets are functions of the local key, length and
penalty only. No query-dependent scores are loaded into a chip. -/
structure Input (bank : Panel ι a b) (t : Nat) (m : Metric) (q : Mask)
    (key : ι → Mask) (penalty : ι → Nat) : Prop where
  same : ∀ i, q.length = (key i).length
  assigned : ∀ i, bank.cost i = m.cost q (key i) (penalty i)
  ready : ∀ i, Armed (bank.engine i) t (m.budget (key i) (penalty i))
  source : ∃ rows, bank.Stream t rows ∧
    ∀ i, rows.map (· i) = m.tests q (key i)

variable {m : Metric} {q : Mask} {key : ι → Mask} {penalty : ι → Nat}

theorem Input.counted (start : bank.Input t m q key penalty) (one : ι) :
    bank.Round 0 (t+4*(m.copies*q.length)) := by
  obtain ⟨rows, source, same⟩ := start.source
  have span : rows.length = m.copies*q.length := by
    rw [← m.size (start.same one), ← same one, List.length_map]
  rw [← span]
  apply tally _ source
  intro i
  rw [same, start.assigned, ← m.charged (start.same i)]
  exact start.ready i

theorem Input.reply (start : bank.Input t m q key penalty)
    (wire : bank.Wired (t+4*(m.copies*q.length))) (i : ι) (j : Fin b) :
    let x := m.cost q (key i) (penalty i)
    let e := bank.epoch (t+4*(m.copies*q.length)) x
    bank.Sunk (pulseAt e j.val) 2 ∧
      (bank.Sunk (pulseAt e j.val) 1 ↔
        ∃ k, m.cost q (key k) (penalty k) = x ∧ bank.value k j) := by
  dsimp only
  let d := bank.cost i
  let base := t+4*(m.copies*q.length)
  rw [← start.assigned i]
  have occ : bank.occupied d := (bank.valid d).mpr ⟨i, rfl⟩
  obtain ⟨clk, payload⟩ := ranked wire (start.counted i) d
  constructor
  · have hi : pulseAt (bank.epoch base d) j.val < bank.epoch base (d+1) := by
      rw [following, later, if_pos occ]
      unfold pulseAt release
      omega
    exact (clk _ (by unfold pulseAt base; omega) hi).mpr ⟨occ, j, rfl⟩
  have bit := payload occ j (pulseAt (bank.epoch base d) j.val)
    (Nat.le_add_right _ 2) (Nat.le_add_right _ 1)
  simpa only [base, d, start.assigned] using bit

end Panel

end Pinwheel.Collective.Rank
