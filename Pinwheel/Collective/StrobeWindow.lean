import Pinwheel.Collective.Strobe

/-! One strobe. The signal at the next strobe remains readable with up to
four early ticks of lookback. One tick later it has already expired. -/
namespace Pinwheel.Collective.Strobe

open Program.StreamingReady Pipeline
open Feedback.Drain (Fell)

variable {bus t f i j n k m : Nat} {p : Program} {h : Execution bus p}
variable {low : Fin 256} {g : Shape} {b : Bool}

def showBit (g : Shape) (b : Bool) := if b then g.pulse else g.rest

def Silent (h : Execution bus p) (f t : Nat) (sense := true) :=
  ∀ i, f ≤ i → i < t → contact h i sense = false

structure Stage (g : Shape) (h : Execution bus p) (t n : Nat) (b : Bool) : Prop where
  armed : Waiting g h t n
  output : ∀ d, d ≤ 4 → (h.state (t-d)).pins = showBit g b

theorem Waiting.silent (w : Waiting g h f n low) (lo : f ≤ t) (quiet : Silent h f t g.sense) :
    Waiting g h t n low := by
  induction lo
  · exact w
  rename_i t lo ih
  have here := (ih (fun i a b => quiet i a (by omega))).poll
  rw [if_neg (by rw [quiet t lo (by omega)]; decide)] at here
  exact here

theorem Waiting.rest (w : Waiting g h f n low) (lo : f+2 ≤ i) (hi : i ≤ t+2)
    (quiet : Silent h f t g.sense) : (h.state i).pins = g.rest := by
  have seen := w.silent (t := i-2) (by omega) (fun j a b => quiet j a (by omega))
  rw [show i = i-2+2 by omega]; exact seen.pins

theorem Waiting.skip (w : Waiting g h t n) (no : Silent h t (t+8) g.sense) :
    Stage g h (t+8) n false := by
  refine ⟨w.silent (by omega) no, ?_⟩
  intro d small; exact w.rest (by omega) (by omega) no

theorem Waiting.enter (w : Waiting g h t n low) (hit : contact h t g.sense) :
    Active g (h.state (t+3)) .high n g.rest 0 low := by
  have x := w.poll; rwa [if_pos hit] at x

theorem Waiting.hit (w : Waiting g h t (n+2)) (hit : contact h t g.sense) :
    Waiting g h (t+7) (n+1) ∧ ∀ i, t+4 ≤ i → i < t+9 → (h.state i).pins = g.pulse := by
  exact (w.enter hit).next.train

theorem Waiting.advance (w : Waiting g h t (n+2)) (quiet : Silent h (t+1) (t+8) g.sense) :
    Stage g h (t+8) (n+1+(!contact h t g.sense).toNat) (contact h t g.sense) := by
  cases bit : contact h t g.sense
  · apply w.skip; intro i lo hi; rcases Nat.eq_or_lt_of_le lo with rfl|later
    · exact bit
    exact quiet i later hi
  obtain ⟨next, beam⟩ := w.hit bit
  refine ⟨next.silent (by omega) (fun i a b => quiet i (by omega) b), ?_⟩
  intro d le; exact beam _ (by omega) (by omega)

structure Launch (g : Shape) (h : Execution bus p) (s n : Nat) : Prop where
  word : p.fetch 0 = some g.word
  cmd : (h.input s).command = 3
  ok : (h.state s).canStart (h.input s)
  count : (h.input s).startCount.toNat = n+1

def lead (hot : Bool) := if hot then 6 else 11

theorem Launch.begin (start : Launch g h f n) :
    Waiting g h (f+5) (n+1) ∧ ∀ i, f+2 ≤ i → i < f+7 → (h.state i).pins = g.pulse := by
  exact (command start.word start.cmd start.ok start.count).train

theorem Launch.arm (start : Launch g h f n) (align : f+lead b = t)
    (quiet : Silent h (f+5) t g.sense) : Stage g h t (n+1) b := by
  cases b
  · change f+11 = t at align
    have w := start.begin.1
    exact ⟨w.silent (by omega) quiet, fun d le => w.rest (by omega) (by omega) quiet⟩
  change f+6 = t at align
  exact ⟨start.begin.1.silent (by omega) quiet, fun d le => start.begin.2 _ (by omega) (by omega)⟩

end Pinwheel.Collective.Strobe
