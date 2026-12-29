import Pinwheel.Collective.Detectors

/-! Resolve the two sender outputs and locate the latest possible
detector events. The latch can subsequently sink X. -/
namespace Pinwheel.Collective.Comparison

open Program.StreamingReady
open Pipeline

def pairOf (a b : Pins) : Pair :=
  (!a.enabled[0] && !a.enabled[1] && !b.enabled[1],
   !b.enabled[0] && !a.enabled[2] && !b.enabled[2])

def nets (a b c : Pins) : Pair :=
  (!c.enabled[0] && (pairOf a b).1, (pairOf a b).2)

variable {a : Nat} {lt eq : Bool} {xs ys : List Bool} {c d : Nat}

private theorem oneBit : ∀ lt x y,
    List.zipWith pairOf (frame lt x) (frame lt y) = block lt (x, y) := by decide +kernel

private theorem endBits : ∀ eq,
    List.zipWith pairOf (closing eq) (closing eq) = ending eq := by decide +kernel

private theorem bodyLength (xs : List Bool) (lt : Bool) :
    (xs.flatMap (frame lt)).length = xs.length * 4 := by
  simp only [List.length_flatMap, frame, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate_nat]

private theorem dataPairs (lt : Bool) (size : xs.length = ys.length) :
    List.zipWith pairOf (xs.flatMap (frame lt)) (ys.flatMap (frame lt)) =
      (xs.zip ys).flatMap (block lt) := by
  induction xs generalizing ys
  all_goals cases ys
  all_goals simp only [List.length_cons, List.length_nil, Nat.succ.injEq,
    Nat.succ_ne_zero, Nat.zero_ne_add_one, List.flatMap_nil, List.zipWith_nil_left,
    List.zip_nil_left] at *
  rename_i x xs ih y ys
  rw [List.flatMap_cons, List.flatMap_cons, List.zipWith_append (by rfl), oneBit, ih size,
    List.zip_cons_cons, List.flatMap_cons]

theorem resolve (lt eq : Bool) (size : xs.length = ys.length) :
    List.zipWith pairOf (payload lt eq xs) (payload lt eq ys) = message lt eq xs ys := by
  rw [payload, payload, List.zipWith_append rfl, List.zipWith_cons_cons,
    List.zipWith_append (by rw [bodyLength, bodyLength, size]), dataPairs lt size, endBits]
  simp only [message, List.append_assoc]
  cases lt
  all_goals rfl

theorem alwaysSink {p : Pins} (h : p ∈ payload lt eq xs) : p.levels = 0 := by
  simp only [payload, List.mem_append, List.mem_cons, List.mem_flatMap] at h
  rcases h with held | rfl | ⟨b, _, inFrame⟩ | tail
  · simp at held
    rw [held]
    rfl
  · rfl
  · simp [frame] at inFrame
    rcases inFrame with rfl | rfl <;> rfl
  · simp [closing, pulsePins, ask, flush] at tail
    rcases tail with rfl | rfl | rfl | rfl | rfl <;> rfl

def Unclamped (a₀ b₀ : Sender a lt eq) (wave : Wave) : Prop :=
  ∀ t, t < wave.length →
    (a₀.state t).pins.levels = 0 ∧ (b₀.state t).pins.levels = 0 ∧
    pairOf (a₀.state t).pins (b₀.state t).pins = raw wave t

theorem unforced {a₀ b₀ : Sender a lt eq} (size : xs.length = ys.length)
    (left : Emits a₀ 0 (payload lt eq xs)) (right : Emits b₀ 0 (payload lt eq ys)) :
    Unclamped a₀ b₀ (message lt eq xs ys) := by
  rw [← resolve lt eq size]
  intro t h
  have limits := h
  simp only [List.length_zipWith, Nat.lt_min] at limits
  have l := left.get t limits.1
  have r := right.get t limits.2
  rw [Nat.zero_add] at l r
  rw [l, r, raw, List.getElem?_eq_getElem h, List.getElem_zipWith]
  exact ⟨alwaysSink (List.getElem_mem _), alwaysSink (List.getElem_mem _), rfl⟩

private theorem closingBounds {start : Wave}
    (run : Responds (start ++ ending eq) c d) :
    c ≤ start.length + 9 ∧ d ≤ start.length := by
  refine ⟨(latch_time.mp run.1).2 _ ?_, run.2.2 _ ?_⟩
  · rw [raw, List.getElem?_append_right (by omega)]
    simp [ending]
  · simp [clamped, raw, ending]

theorem bounds (size : xs.length = ys.length) (run : Responds (message lt eq xs ys) c d) :
    c ≤ 4 * xs.length + 14 ∧ d ≤ 4 * xs.length + 5 ∧
    (message lt eq xs ys).length = 4 * xs.length + 21 := by
  obtain ⟨xc, yd⟩ := closingBounds run
  simp only [message, ending, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, List.length_flatMap, block, List.map_const', List.sum_replicate_nat,
    List.length_zip, ← size, Nat.min_self] at xc yd ⊢
  omega

end Pinwheel.Collective.Comparison
