import Pinwheel.Collective.Pipeline
import Pinwheel.Collective.Selection

/-! Linking two actual Ready step histories by one ideal pulled-up wire.
The counter sees event on input 1 and the reader sees its data on input
0. Both use the same raw clock. The unconnected pins are unconstrained. -/
namespace Pinwheel.Collective.Pipeline

open Selection
open Program.StreamingReady

variable {a b : Nat} {c : History a counter} {r : History b reader}
variable {t u v k : Nat} {wave : Wave} {bit : Bool}

def Linked (c : History a counter) (r : History b reader) : Prop :=
  ∀ i, (r.input i).rawInputs[1] = !(c.state i).pins.enabled[0]

def Presents (c : History a counter) (r : History b reader) (t : Nat) (wave : Wave) : Prop :=
  ∀ i, (asserted c (t + i), label r (t + i)) = wave[i]?.getD (true, false)

def Low (c : History a counter) (t u : Nat) : Prop :=
  ∀ i, t ≤ i → i < u → (c.state i).pins = held

/-- The two already-sampled raw edges are also covered by the hold. -/
def Ready (c : History a counter) (t k : Nat) : Prop :=
  Low c t (t + 2) ∧ At (c.state (t + 2)) .waiting (k + 1)

def Releases (c : History a counter) (r : History b reader) (t : Nat) (bit : Bool) : Prop :=
  ∃ u, t ≤ u ∧ Low c t u ∧ (c.state u).pins = ({} : Pins) ∧
    (c.state u).phase = .completed ∧ label r u = bit

/-- No earlier read in this interval. The chosen bit appears as the sole
sample of the last cell and as a one-bit engine push. -/
def Delivers (c : History a counter) (r : History b reader) (t : Nat) (bit : Bool) : Prop :=
  ∃ u, t ≤ u ∧ Low c t u ∧ (c.state u).phase = .completed ∧
    (∀ i, t ≤ i → i < u → (r.state (i + 2)).rxEvent = []) ∧
    (r.state (u + 2)).rxEvent = [bit] ∧
    (r.state (u + 2)).enginePush = some ⟨if bit then 1 else 0, 0⟩ ∧
    (r.state (u + 5)).phase = .completed

private theorem advance (d : Nat) (p : Presents c r t wave) :
    Presents c r (t + d) (wave.drop d) := by
  intro i
  rw [Nat.add_assoc, List.getElem?_drop]
  exact p _

private theorem Low.empty (c : History a counter) (t : Nat) : Low c t t :=
  fun _ lower upper => False.elim (Nat.not_lt_of_le lower upper)

private theorem Low.join (x : Low c t u) (y : Low c u v) : Low c t v := by
  intro i beginAt endBy
  by_cases mid : i < u
  · exact x i beginAt mid
  · exact y i (Nat.le_of_not_lt mid) endBy

private theorem next_hit (init : Ready c t k) (p : Presents c r t wave) :
    ∃ u, t ≤ u ∧ Low c t u ∧ Ready c u k ∧ Presents c r u (seek wave) ∧
      asserted c u = true := by
  induction wave generalizing t
  · have h := congrArg Prod.fst (p 0)
    exact ⟨t, Nat.le_refl _, Low.empty c t, init, p, h⟩
  rename_i x xs ih
  have e : asserted c t = x.1 := congrArg Prod.fst (p 0)
  by_cases marked : x.1 = true
  · rw [show seek (x :: xs) = x :: xs by simp [seek, marked]]
    exact ⟨t, Nat.le_refl _, Low.empty c t, init, p, e.trans marked⟩
  have next : Ready c (t + 1) k := by
    have hold := polling c init.2
    rw [if_neg (fun yes => marked (e.symm.trans yes))] at hold
    refine ⟨?_, hold⟩
    intro i l u
    by_cases h : i < t + 2
    · exact init.1 i (by omega) h
    · rw [show i = t + 2 by omega]
      exact init.2.output
  obtain ⟨u, l, down, active, data, hit⟩ := ih next (advance 1 p)
  have zero : x.1 = false := Bool.eq_false_iff.mpr marked
  rw [show seek (x :: xs) = seek xs by simp [seek, zero]]
  have low : Low c t (t + 1) := fun i a b => init.1 i a (by omega)
  exact ⟨u, by omega, low.join down, active, data, hit⟩

private theorem continue_count (init : Ready c t (k + 1)) (hit : asserted c t = true) :
    Low c t (t + 8) ∧ Ready c (t + 8) k := by
  obtain ⟨again, holds⟩ := rearm c init.2 hit
  have low : Low c (t + 2) (t + 8 + 2) := by
    intro i a b
    let d : Fin 8 := ⟨i - (t + 2), by omega⟩
    have eq : i = t + 2 + d.val := (Nat.add_sub_of_le a).symm
    rw [eq]
    exact holds d
  exact ⟨fun i a b => (init.1.join low) i a (by omega), fun i a b => low i (by omega) b, again⟩

private theorem last_hit (init : Ready c t 0) (hit : asserted c t = true)
    (p : Presents c r t wave) : Releases c r t (wave[5]?.getD (true, false)).2 := by
  obtain ⟨at3, at4, off, final⟩ := release c init.2 hit
  refine ⟨t + 5, Nat.le_add_right _ _, ?_, off, final, congrArg Prod.snd (p 5)⟩
  apply init.1.join
  intro i a b
  have indices : i = t + 2 ∨ i = t + 3 ∨ i = t + 4 := by omega
  rcases indices with rfl | rfl | rfl
  · exact init.2.output
  · exact at3
  · exact at4

private theorem extend_release (before : t ≤ u) (low : Low c t u) (rest : Releases c r u bit) :
    Releases c r t bit := by
  obtain ⟨v, after, down, pins, phase, read⟩ := rest
  exact ⟨v, Nat.le_trans before after, low.join down, pins, phase, read⟩

private theorem propagate (link : Linked c r) (arm : Armed (r.state (t + 2)))
    (rel : Releases c r t bit) : Delivers c r t bit := by
  obtain ⟨u, before, down, pins, terminal, data⟩ := rel
  have heldLow : ∀ i, t ≤ i → i < u → asserted r i = false := by
    intro i start stop
    rw [sees_bit, link, down i start stop]
    rfl
  have waitingUntil : ∀ i, t ≤ i → i ≤ u → Armed (r.state (i + 2)) := by
    intro i start
    induction start
    · exact fun _ => arm
    · rename_i m past ih
      intro stop
      exact (waiting r (ih (by omega)) (heldLow m past stop)).2
  have go : asserted r u = true := by
    rw [sees_bit, link, pins]
    rfl
  have last := waitingUntil u before (Nat.le_refl _)
  obtain ⟨found, push⟩ := capture r last go
  rw [← data]
  refine ⟨u, before, down, terminal, ?_, found, push, reader_stop r last go⟩
  exact fun i start stop => (waiting r (waitingUntil i start (by omega)) (heldLow i start stop)).1

/-- At every count representable by the armed state, the actual counter
releases the wire when the abstract selector's result is available. -/
theorem selects (init : Ready c t k) (p : Presents c r t wave) :
    Releases c r t (read 5 8 k wave) := by
  induction k generalizing t wave
  all_goals obtain ⟨u, before, low, active, data, hit⟩ := next_hit init p
  all_goals apply extend_release before low
  · exact last_hit active hit data
  rename_i k ih
  obtain ⟨down, again⟩ := continue_count active hit
  exact extend_release (Nat.le_add_right u 8) down (ih again (advance 8 data))

/-- Composition at the wire boundary for arbitrary valid slots. The first
slot has index zero. The start count is k + 1. -/
theorem pipeline (link : Linked c r) (init : Ready c t k) (arm : Armed (r.state (t + 2)))
    (slots : List Slot) (valid : ∀ s ∈ slots, s.Valid 5 8)
    (p : Presents c r t (slots.flatMap Slot.wave)) :
    Delivers c r t ((labels slots)[k]?.getD false) := by
  rw [← selection k slots valid]
  exact propagate link arm (selects init p)

/-- Tie the data line to ready. Each marked slot now contributes true,
so the same devices compare the number of marks with the start count. -/
theorem compares (link : Linked c r) (init : Ready c t k) (arm : Armed (r.state (t + 2)))
    (slots : List Slot) (valid : ∀ s ∈ slots, s.Valid 5 8)
    (active : ∀ s ∈ slots, s.mark = true → s.label = true)
    (p : Presents c r t (slots.flatMap Slot.wave)) :
    Delivers c r t (decide (k < (labels slots).length)) := by
  suffices eq : read 5 8 k (slots.flatMap Slot.wave) = decide (k < (labels slots).length) by
    rw [← eq]
    exact propagate link arm (selects init p)
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact threshold _ slots valid active

private theorem all_positions (xs : List Slot) (marks : ∀ s ∈ xs, s.mark = true) :
    labels xs = xs.map Slot.label := by
  induction xs
  · rfl
  rename_i x xs ih
  specialize ih (fun z hz => marks z (List.mem_cons_of_mem _ hz))
  simpa [labels, marks x (by simp)] using ih

theorem lookup {n : Nat} {β : Type} (f : Fin n → β → Bool) (row : Fin n) (column : β)
    (link : Linked c r) (init : Ready c t row.val) (arm : Armed (r.state (t + 2)))
    (slots : List Slot) (valid : ∀ s ∈ slots, s.Valid 5 8)
    (marks : ∀ s ∈ slots, s.mark = true)
    (data : slots.map Slot.label = List.ofFn (fun i => f i column))
    (p : Presents c r t (slots.flatMap Slot.wave)) :
    Delivers c r t (f row column) := by
  have answer := pipeline link init arm slots valid p
  simpa [all_positions slots marks, data] using answer

end Pinwheel.Collective.Pipeline
