import Pinwheel.Collective.TeamCount

/-! Two independent periodic sources suffice. Verify any legal
pair of lengths including the extra low tick and trailing edge. -/
namespace Pinwheel.Collective.Team

open Classical Program.StreamingReady Pipeline Skew
open Strobe hiding hits
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}
open Options (hits)
variable {ok : Prop}
variable {low high : Fin 256}

def trainCell (low high : Fin 256) : Cell :=
  {lowDuration := low, highDuration := high, lowPins := Mirror.shade}

def phase (low high : Fin 256) (i : Nat) : Pins :=
  if low.val+2 ≤ i ∧ i < low.val+high.val+3 then {} else Mirror.shade

theorem sample (low high : Fin 256) (last : Bool) :
    Span.pins (trainCell low high) last false =
      List.replicate (low.val+1) Mirror.shade ++ List.replicate (high.val+1) ({} : Pins) ++
        [Mirror.shade] := by
  cases last <;> simp [Span.pins,Program.Streaming.Cell.dataPins,Program.Streaming.Cell.basePins,
    trainCell,Mirror.shade]

theorem pattern (low high : Fin 256) : Alternate.Pattern (trainCell low high)
    (low.val+high.val+3) (phase low high) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro b
    cases b <;> simp [Program.Streaming.Cell.basePins,trainCell,Mirror.shade]
  intro last i
  rw [sample,List.append_assoc,phase]
  by_cases a : i.val < low.val+1
  · rw [List.getElem?_append_left (by rw [List.length_replicate]; omega),
      List.getElem?_replicate,if_pos a,if_neg (by omega)]
  rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),List.length_replicate]
  by_cases b : i.val < low.val+high.val+2
  · rw [List.getElem?_append_left (by rw [List.length_replicate]; omega),
      List.getElem?_replicate,if_pos (by omega),if_pos (by omega)]
  rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),List.length_replicate]
  rw [show i.val-(low.val+1)-(high.val+1) = 0 by omega,if_neg (by omega)]
  rfl

theorem wave (go : Alternate.Timed h (trainCell low high) f n)
    (size : low.val+high.val+3 = q) (le : j ≤ n)
    (l : f+q*j ≤ i) (r : i ≤ f+q*j+q) :
    (h.state i).pins =
      if f+q*j+low.val+2 ≤ i ∧ i < f+q*j+q then {} else Mirror.shade := by
  obtain ⟨_,start,out,_⟩ := go.wave (pattern low high)
  rw [size] at out
  rcases Nat.eq_or_lt_of_le l with eq|lt
  · rw [if_neg (by omega),← eq]
    cases j
    · simpa [trainCell] using start
    rename_i j
    have pins := out j (by omega) q (by omega) (Nat.le_refl _)
    rw [phase,if_neg (by omega)] at pins
    rwa [Nat.mul_succ,← Nat.add_assoc]
  have pins := out j le (i-(f+q*j)) (by omega) (by omega)
  rw [phase,show f+q*j+(i-(f+q*j)) = i by omega] at pins
  rw [pins]
  split <;> split <;> first | rfl | omega

end Pinwheel.Collective.Team
