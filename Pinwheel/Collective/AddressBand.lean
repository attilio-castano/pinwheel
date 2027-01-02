import Pinwheel.Collective.AddressMask

/-! Consecutive addresses and arbitrary thresholds with only the
start date under control. Use the same solid stream for both directions. -/
namespace Pinwheel.Collective.Address

open Classical Program.StreamingReady Pipeline Skew Team
open Strobe hiding hits
open Options (hits)
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}

def barCell (low : Fin 256) : Cell :=
  {lowDuration := low, lowPins := Mirror.shade, highPins := Mirror.shade}

variable {low : Fin 256}

theorem steady (low : Fin 256) : Mirror.Solid (barCell low) (low.val+3) := by
  refine ⟨by omega,rfl,rfl,rfl,?_,?_,?_⟩
  · simp [Span.size,barCell]
  · intro b; cases b <;> simp [Program.Streaming.Cell.basePins,barCell,Mirror.shade]
  intro last i
  cases last <;> simp [Span.pins,Program.Streaming.Cell.dataPins,
    Program.Streaming.Cell.basePins,barCell,Mirror.shade]
  all_goals rw [List.getElem_append]; split
  all_goals simp
  all_goals rcases (show i.val-(low.val+1) = 0 ∨ i.val-(low.val+1) = 1 by omega)
    with h|h <;> simp [h]

theorem band (go : Alternate.Timed h (barCell low) (after u e a+2) m)
    (length : low.val+3 = stride u) (size : 3 ≤ u.val) (v : Fin 3) (lag : Lag) :
    Table (quietPin h v lag) u e n (outside a (a+(m+1))) := by
  have bar := (steady _).line go v lag
  have r : 7 ≤ stride u := by unfold stride; omega
  rw [length] at bar
  apply interval bar (by omega)
  unfold after
  rw [Nat.mul_add]
  omega

theorem minimum (go : Alternate.Timed h (barCell low) f n)
    (length : low.val+3 = stride u) (size : 3 ≤ u.val)
    (finish : f+stride u*(n+1) = after u e a+2) (fit : a ≤ n+1)
    (v : Fin 3) (lag : Lag) :
    Table (quietPin h v lag) u e n (fun j => a ≤ j) := by
  have bar := (steady _).line go v lag
  have r : 7 ≤ stride u := by unfold stride; omega
  have endAt : f ≤ e+2 := by
    have := Nat.mul_le_mul_left (stride u) fit
    unfold after at finish
    omega
  obtain ⟨d,mask⟩ := bar
  intro j le i lo hi
  rw [mask,length,finish]
  have := d.prior i
  have := d.now i
  constructor
  · intro yes
    apply Nat.le_of_not_gt
    intro lt
    have := gap u e lt
    have : e ≤ after u e j := Nat.le_add_right _ _
    omega
  intro l
  right
  have := Nat.mul_le_mul_left (stride u) l
  unfold after at *
  omega

theorem cap (go : Alternate.Timed h (barCell low) (after u e b+2) n)
    (length : low.val+3 = stride u) (size : 3 ≤ u.val)
    (v : Fin 3) (lag : Lag) :
    Table (quietPin h v lag) u e n (fun j => j < b) := by
  intro j le i lo hi
  rw [band go length size v lag j le i lo hi,outside]
  omega

theorem limits {p' : Program} {out : Execution bus p'}
    (min : Alternate.Timed h (barCell low) f n)
    (max : Alternate.Timed out (barCell low) (after u e b+2) n)
    (length : low.val+3 = stride u) (size : 3 ≤ u.val)
    (finish : f+stride u*(n+1) = after u e a+2) (fit : a ≤ n+1)
    (v w : Fin 3) (d d' : Lag) :
    Table (together (quietPin h v d) (quietPin out w d')) u e n
      (fun j => a ≤ j ∧ j < b) := by
  exact (minimum min length size finish fit v d).and (cap max length size w d')

end Pinwheel.Collective.Address
